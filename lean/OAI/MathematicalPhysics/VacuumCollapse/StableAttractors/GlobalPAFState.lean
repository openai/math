module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFNewton
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatCompact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HK.Q1HKCut

/-!
# AF states in constraint variables

Throughout, `j` for a state space denotes the **source** order;
the H and K orders therefore are j+2 and j+1. We work at high j, ≥12,
without trying to optimize thresholds here.

Three tools:
* Slope multiplication: difference and Taylor estimates in weighted
  spaces. Most importantly a two-point error in linearization around
  a third point, for the low-order implicit argument.
* Renormalize the nonlinear term by powers of the bracket. It gains both
  regularity and decay, since it's quadratic in the polar variables.
* Differential potential converter Z from [V] P3.2.

Final results here on Z∆⁻¹ composed with the linearized
constraints. Finite-dimensional correction and approximation
in `Correction`; density via duality in `Adjoint`, `Asymptotic`, `Density`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option synthInstance.maxSize 512

open scoped Dominance

open Set Filter Gauge AFWeight
open scoped Accelerate FastAdditive Topology ContDiff

namespace AF.FastFD

-- Shortcuts useful at the large concrete normed spaces here (align
-- typeclass paths and avoid detours e.g. through Noetherianness).

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

scoped instance (priority := 2100) : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
scoped instance (priority := 2100) : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

scoped instance (priority := 2100) : FiniteDimensional ℝ ℝ := inferInstance
scoped instance (priority := 2100) {ι : Type} [Fintype ι] : FiniteDimensional ℝ (ι → E) :=
  inferInstance
scoped instance (priority := 2100) : FiniteDimensional ℝ (E × F) := inferInstance
scoped instance (priority := 2100) : FiniteDimensional ℝ (E →L[ℝ] F) := inferInstance

end AF.FastFD

open scoped AF.FastFD

/-! ## Weighted nonlinear calculus -/

variable {m : Mode} {j : ℕ} {δ σ : ℝ} {a b : ℋ ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f g h : ℋ (X 3 → E)} {x : X 3}

/-- The entire range stays safely in U. -/
def Stays (f : ℋ (X 3 → E)) (U : Set E) :=
  ∀ x : ℋ (X 3), ∃ y ∈ U, Cv (f x) y

variable {U : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Stays.mem (hf : Stays f U) (hu : IsOpen U) : Ev (∀ y, f y ∈ U) :=
  Ev.forall_iff.mpr fun y => by
    obtain ⟨z, hz, hc⟩ := hf y
    exact hc.ev (hu.eventually_mem hz)

omit [FiniteDimensional ℝ F] in
theorem Stays.extend3 (hf : Stays f U) (hg : Stays g U) (hh : Stays h U)
    (hu : IsOpen U) {p : E → F} (hp : COn ⊤ p U) :
    ∃ q, ContDiff ℝ ∞ q ∧
      Ev (∀ y, p =ᶠ[𝓝 (f y)] q ∧ p =ᶠ[𝓝 (g y)] q ∧ p =ᶠ[𝓝 (h y)] q) := by
  obtain ⟨K, hK, sK, mK⟩ := uniform_compact_range hu hf
  obtain ⟨L, hL, sL, mL⟩ := uniform_compact_range hu hg
  obtain ⟨M, hM, sM, mM⟩ := uniform_compact_range hu hh
  obtain ⟨q, hq, he⟩ := COn.extend_closed (hK.union (hL.union hM)).isClosed hu
    (union_subset sK (union_subset sL sM)) hp
  refine ⟨q, hq, ?_⟩
  evt [mK, mL, mM]
  exact fun y => ⟨he _ (Or.inl (mK y)), he _ (Or.inr (Or.inl (mL y))),
    he _ (Or.inr (Or.inr (mM y)))⟩

abbrev NiceW (j : ℕ) (f : ℋ (X 3 → E)) := WDom .sup j 0 f 1

namespace RDom

theorem neval (hf : NiceW j f) (hj : 6 ≤ j) (x : ℋ (X 3)) :
    ordinary.Dom (f x) 1 := by simpa using hf.weval hj x

theorem wnice (hf : WDom m j δ f 1) (hd : δ ≤ 0) : NiceW j f :=
  hf.wsup.wmono le_rfl hd

theorem wconst' (v : E) (j : ℕ) : NiceW j (fun _ => v) :=
  wconst (by dominance only) _

theorem wapply (hf : WDom m j δ f a)
    {g : ℋ (X 3 → E →L[ℝ] F)} (hg : WDom .sup j σ g b) (hj : 12 ≤ j) :
    WDom m j (δ + σ) (fun x => g x (f x)) (a * b) :=
  hf.wbil hg hj (ContinuousLinearMap.apply ℝ F)

theorem napply (hf : WDom m j δ f a)
    {g : ℋ (X 3 → E →L[ℝ] F)} (hg : NiceW j g) (hj : 12 ≤ j) :
    WDom m j δ (fun x => g x (f x)) a := by
  simpa using hf.wapply hg hj

theorem wshift (hf : WDom m j δ f a) (hj : 12 ≤ j) (r : ℝ)
    (he : δ + r = σ) :
    WDom m j σ (fun x => (bracket x ^ r) • f x) a := by
  simpa only [he, mul_one] using! hf.wbil (wbracket j r) hj
    (ContinuousLinearMap.lsmul ℝ ℝ).flip

variable {p : E → F}

theorem wcomp_open (hf : NiceW j f) (sf : Stays f U) (hu : IsOpen U)
    (hp : COn ⊤ p U) (hj : 12 ≤ j) : NiceW j (fun x => p (f x)) := by
  obtain ⟨q, hq, he⟩ := sf.extend3 sf sf hu hp
  apply (hf.wcomp hj hq).congr
  evt [he]
  exact funext fun x => (he x).1.eq_of_nhds.symm

def secant (p : E → F) (z : E × E) := slopeMap p (z.2, z.1 - z.2)

section
omit [FiniteDimensional ℝ E]

theorem smooth_secant (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (secant p) :=
  (contDiff_slopeMap (k := ⊤) (by simpa using hp)).comp (by fun_prop)

theorem secant_self (p : E → F) (x : E) : secant p (x, x) = fderiv ℝ p x := by
  rw [secant, sub_self, slopeMap_zero]

theorem secant_apply (hp : ContDiff ℝ ∞ p) (x y : E) :
    secant p (x, y) (x-y) = p x - p y := by
  rw [secant, slopeMap_apply, add_sub_cancel]
  exact fun _ _ => hp.contDiffAt.of_le (by simp)

end

theorem wcomp_diff (hf : NiceW j f) (hg : NiceW j g)
    (hd : WDom m j δ (f - g) a) (hp : ContDiff ℝ ∞ p) (hj : 12 ≤ j) :
    WDom m j δ (fun x => p (f x) - p (g x)) a :=
  (hd.napply ((hf.wpair hg).wcomp hj (smooth_secant hp)) hj).congr
    (Ev.all (funext fun _ => secant_apply hp _ _))

theorem wcomp_diff_open (hf : NiceW j f) (hg : NiceW j g)
    (hd : WDom m j δ (f - g) a) (sf : Stays f U) (sg : Stays g U)
    (hu : IsOpen U) (hp : COn ⊤ p U) (hj : 12 ≤ j) :
    WDom m j δ (fun x => p (f x) - p (g x)) a := by
  obtain ⟨q, hq, he⟩ := sf.extend3 sg sf hu hp
  apply (hf.wcomp_diff hg hd hq hj).congr
  evt [he]
  funext x
  rw [(he x).1.eq_of_nhds, (he x).2.1.eq_of_nhds]

theorem wstrict (hf : NiceW j f) (hg : NiceW j g) (hh : NiceW j h)
    (hd : WDom m j δ (f - g) a)
    (df : WDom .sup j σ (f - h) b) (dg : WDom .sup j σ (g - h) b)
    (sf : Stays f U) (sg : Stays g U) (sh : Stays h U)
    (hu : IsOpen U) (hp : COn ⊤ p U) (hj : 12 ≤ j) :
    WDom m j (δ + σ)
      (fun x => p (f x) - p (g x) - fderiv ℝ p (h x) (f x - g x))
      (a * b) := by
  obtain ⟨q, hq, he⟩ := sf.extend3 sg sh hu hp
  have hc := (hf.wpair hg).wcomp_diff (hh.wpair hh)
    (df.wpair dg) (smooth_secant hq) hj
  apply (hd.wapply hc hj).congr
  evt [he]
  funext x
  rw [(he x).1.eq_of_nhds, (he x).2.1.eq_of_nhds, (he x).2.2.fderiv_eq,
      Pi.sub_apply, sub_apply, secant_apply hq, secant_self]

end RDom

theorem LDom.comp_global (hf : LDom j f x 1) {p : E → F}
    (hp : ContDiff ℝ ∞ p) (hj : 12 ≤ j) : LDom j (fun y => p (f y)) x 1 :=
  hf.comp (by omega) (hp.of_le (WithTop.coe_le_coe.mpr le_top))

theorem LDom.comp_open (hf : LDom j f x 1) (sf : Stays f U)
    (hu : IsOpen U) {p : E → F} (hp : COn ⊤ p U) (hj : 12 ≤ j) :
    LDom j (fun y => p (f y)) x 1 := by
  obtain ⟨q, hq, he⟩ := sf.extend3 sf sf hu hp
  exact (hf.comp_global hq hj).congr
    (he.mono fun [_] he => funext fun y => (he y).1.eq_of_nhds.symm)

theorem LDom.comp_diff_open (hf : LDom j f x 1) (hg : LDom j g x 1)
    (hd : LDom j (f - g) x a) (sf : Stays f U) (sg : Stays g U)
    (hu : IsOpen U) {p : E → F} (hp : COn ⊤ p U) (hj : 12 ≤ j) :
    LDom j (fun y => p (f y) - p (g y)) x a := by
  obtain ⟨q, hq, he⟩ := sf.extend3 sg sf hu hp
  have hc := (hf.pair hg).comp_global (RDom.smooth_secant hq) hj
  refine ((hd.bil hc (by omega) (ContinuousLinearMap.apply ℝ _)).trans
    (by dominance only)).congr ?_
  evt [he]
  funext y
  rw [(he y).1.eq_of_nhds, (he y).2.1.eq_of_nhds]
  exact RDom.secant_apply hq _ _

end

open Global Global.HK
open AFData (g1 mass_profile_contDiff)

namespace AF

/-! ## Coordinates

`fullAt c` makes data from a state in remainder/mass coordinates.
The choices c = 4 and c = 2 are for respectively HK (“encoded”)
and physical variables. Here we work mostly with `full` (c = 4).
-/

abbrev M := Mat 3
abbrev Data := CData (X 3)
abbrev Rhs := X 3 → Y

/-- Two remainders (metric remainder, second field) and mass. -/
abbrev State := Data × ℝ

abbrev dataSpace (m : Mode) (j : ℕ) (δ : ℝ) : RawSpace Data :=
  (space m (j+2) δ M).prod (space m (j+1) (δ - 1) M)

abbrev states (j : ℕ) : RawSpace State :=
  (dataSpace .l2 j (-3/2)).prod (RawSpace.flat ℝ)

abbrev sources (j : ℕ) : RawSpace Rhs := space .l2 j (-7/2) Y

abbrev DataDom (m : Mode) (j : ℕ) (δ : ℝ) (v : ℋ Data) (a : ℋ ℝ) :=
  RDom (dataSpace m j δ) v a

abbrev SDom (j : ℕ) (s : ℋ State) (a : ℋ ℝ) := RDom (states j) s a

abbrev YDom (j : ℕ) (f : ℋ Rhs) (a : ℋ ℝ) := RDom (sources j) f a

/-- Local estimates on the two fields. -/
def DataLoc (j : ℕ) (v : ℋ Data) (x : X 3) (a : ℋ ℝ) :=
  LDom (j+2) v.1 x a ∧ LDom (j+1) v.2 x a

abbrev Idm : M := Mat.one 3

def isotropic : (X 3 → ℝ) →ₗ[ℝ] Data where
  toFun f := (fun x => f x • Idm, 0)
  map_add' _ _ := Prod.ext (funext fun _ => add_smul ..) (add_zero _).symm
  map_smul' _ _ := Prod.ext (funext fun _ => mul_smul ..) (smul_zero _).symm

def flatData : Data := (fun _ => Idm, 0)

def incAt (c : ℝ) : State →ₗ[ℝ] Data :=
  LinearMap.fst ℝ _ _ + (LinearMap.snd ℝ _ _).smulRight (c • isotropic g1)

theorem incAt_apply (c : ℝ) (s) :
    incAt c s = s.1 + (c * s.2) • isotropic g1 := by
  rw [mul_comm, mul_smul]
  rfl

def fullAt (c : ℝ) (s : State) : Data := flatData + incAt c s

theorem incAt_snd (c) (s) : (incAt c s).2 = s.1.2 := by
  rw [incAt_apply]
  change _ + _ • (0 : X 3 → M) = _
  rw [smul_zero, add_zero]

theorem fullAt_snd (c) (s) : (fullAt c s).2 = s.1.2 := by
  change 0 + (incAt c s).2 = _
  rw [zero_add, incAt_snd]

theorem incAt_fst (c) (s) (x) :
    (incAt c s).1 x = s.1.1 x + (c * s.2 * g1 x) • Idm := by
  rw [incAt_apply, mul_smul _ (g1 x)]
  rfl

theorem fullAt_fst (c) (s) (x) :
    (fullAt c s).1 x = Idm + (s.1.1 x + (c * s.2 * g1 x) • Idm) :=
  congrArg (Idm + ·) (incAt_fst ..)

theorem fullAt_sub (c) (s t) : fullAt c s - fullAt c t = incAt c (s-t) := by
  rw [fullAt, fullAt, add_sub_add_left_eq_sub, map_sub]

/-- Metric coefficient 4 for HK variables (H ~ I + 4m/r). -/
abbrev inc := incAt 4
abbrev full := fullAt 4

/-- Principal part on a state. -/
def lin (s : State) : Rhs := L (inc s)

/-- Constraint function. -/
def Φ (s : State) : Rhs := phi 0 (full s)

def nl (s : State) (x : X 3) : Y := N 0 ((full s).1 x) (jet (full s) x)

def low (v w : Data) (x : X 3) : Y :=
  fderiv ℝ (Function.uncurry (N 0)) (valJet v x) (valJet w x)

/-- Its derivative. -/
def D (s t : State) : Rhs := dphi 0 (full s) (inc t)

theorem D_eq (s t) : D s t = lin t + low (full s) (inc t) := rfl

end AF

open AF

variable {k : ℕ} {v w : ℋ Data} {x : X 3} {s t : ℋ State}

namespace AF.DataLoc

theorem congr (h : DataLoc j v x a) (he : Ev (v = w)) : DataLoc j w x a :=
  ⟨h.1.congr (he.mono fun [_] h => congrArg _ h), h.2.congr (he.mono fun [_] h => congrArg _ h)⟩

theorem trans (h : DataLoc j v x a) (hd : ordinary.Dom a b) : DataLoc j v x b :=
  ⟨h.1.trans hd, h.2.trans hd⟩

theorem lower (h : DataLoc j v x a) (hk : k ≤ j) : DataLoc k v x a :=
  ⟨h.1.lower (by omega), h.2.lower (by omega)⟩

theorem add (h : DataLoc j v x a) (g : DataLoc j w x a) :
    DataLoc j (v + w) x a :=
  ⟨h.1.add g.1, h.2.add g.2⟩

theorem sub (h : DataLoc j v x a) (g : DataLoc j w x a) :
    DataLoc j (v - w) x a :=
  ⟨h.1.sub g.1, h.2.sub g.2⟩

end AF.DataLoc

namespace RDom

theorem dataMono (h : DataDom m j δ v a) (hk : k ≤ j) (hd : δ ≤ σ) :
    DataDom m k σ v a :=
  (h.fst.wmono (by omega) hd).prod (h.snd.wmono (by omega) (by linarith only [hd]))

theorem dataLoosen (h : DataDom m j δ v a) (hd : δ < σ) {m' : Mode} :
    DataDom m' j σ v a :=
  (h.fst.wloosen hd).prod (h.snd.wloosen (by linarith only [hd]))

theorem dataSup (h : DataDom m j δ v a) : DataDom .sup j δ v a :=
  h.fst.wsup.prod h.snd.wsup

theorem dataLoc (h : DataDom m j δ v a) (x) : DataLoc j v x a :=
  ⟨h.fst.wloc _, h.snd.wloc _⟩

theorem sMono (h : SDom j s a) (hk : k ≤ j) : SDom k s a :=
  (h.fst.dataMono hk le_rfl).prod h.snd

theorem sMass (h : SDom j s a) : ordinary.Dom s.2 a :=
  (RawSpace.flat_dom _).mp h.snd

theorem sPair {c : ℋ ℝ} (hv : DataDom .l2 j (-3/2) v a)
    (hc : ordinary.Dom c a) : SDom j (v, c) a :=
  hv.prod ((RawSpace.flat_dom _).mpr hc)

theorem flatData_dom : DataDom .sup j 0 flatData 1 :=
  (wconst' Idm _).prod RDom.zero

theorem g1_dom (j) : WDom .sup j (-1) g1 1 := by
  apply WDom.of_sup
  intro i x hx
  by_cases h : ordinary.Dom (radius i) 1
  · obtain ⟨r, hr⟩ := h.exists_cv
    have hr0 := hr.mem_closed isClosed_Ici (Rge i)
    change 1 ≤ r at hr0
    exact ((LDom.const (local_smooth mass_profile_contDiff j _)).dilate hr
      (by linarith only [hr0])).trans (by dominance only [h, Rpos i])
  have hx0 := hx.resolve_right h
  have hf : CAt j AFWeight.K x := (contDiffAt_len hx0).inv (len_ne_zero.mpr hx0)
  have hh := (LDom.const hf.hAt).smul (c := (radius i)⁻¹) Dom.refl
  refine (hh.trans (by dominance only [Rpos i])).congr_cv fun y hy => ?_
  have hg := len_far_ev (escapes_smul h hy hx0)
  evt [hg]
  rw [g1_far hg.le, K_smul _ (radius_pos i)]
  rfl

theorem isotropic_dom {f : ℋ (X 3 → ℝ)}
    (hf : WDom m (j+2) δ f a) : DataDom m j δ (isotropic f) a :=
  (hf.wclm ((ContinuousLinearMap.id ℝ ℝ).smulRight Idm)).prod RDom.zero

theorem iso_mass {r : ℋ ℝ} (hr : ordinary.Dom r a) :
    DataDom .sup j (-1) (r • isotropic g1) a :=
  ((isotropic_dom (g1_dom _)).smul hr).trans (by dominance only)

theorem sIncAt (h : SDom j s a) (c) : DataDom .sup j (-1) (incAt c s) a := by
  simp_rw [incAt_apply]
  exact (h.fst.dataLoosen (by norm_num)).add
    (iso_mass (by dominance only [h.sMass]))

theorem sFullAt (h : SDom j s 1) (c) : DataDom .sup j 0 (fullAt c s) 1 :=
  flatData_dom.add ((h.sIncAt c).dataMono le_rfl (by norm_num))

theorem sInc (h : SDom j s a) : DataDom .sup j (-1) (inc s) a :=
  h.sIncAt _

theorem sFull (h : SDom j s 1) : DataDom .sup j 0 (full s) 1 :=
  h.sFullAt _

end RDom

namespace AF

theorem pd_full (s : State) (i) : pd i (full s).1 = pd i (inc s).1 := by
  funext x
  change fderiv ℝ (fun y => Idm + (inc s).1 y) x _ = _
  rw [fderiv_const_add]
  rfl

theorem jet_full (s : State) : jet (full s) = jet (inc s) := by
  funext x
  simp only [jet, pd_full]
  rw [fullAt_snd, incAt_snd]

theorem Φ_eq (s : State) : Φ s = lin s + nl s := by
  funext x
  simp only [Φ, phi, lin, nl, Pi.add_apply, L, pd_full]
  rw [fullAt_snd, incAt_snd]

def Reg (v : Data) := ∀ x, CAt 2 v.1 x ∧ CAt 1 v.2 x

theorem lin_sub {s t} (hs : Reg (inc s)) (ht : Reg (inc t)) :
    lin (s-t) = lin s - lin t := by
  rw [lin, map_sub]
  exact funext fun x => HK.L_sub (hs x).1 (hs x).2 (ht x).1 (ht x).2

end AF

theorem RDom.dataReg (hv : DataDom m j δ v a) (hj : 6 ≤ j) : Ev (Reg v) := by
  evt [hv.fst.wC (k := 2) (by omega), hv.snd.wC (k := 1) (by omega)] with h g
  exact fun x => ⟨h x, g x⟩

namespace AF

theorem states_reg {s : State} (hs : (states j).Has s) (hj : 6 ≤ j) :
    Reg (inc s) ∧ Reg (full s) :=
  ⟨Ev.const_iff.mp ((RDom.const hs).sInc.dataReg hj),
   Ev.const_iff.mp ((RDom.const hs).sFull.dataReg hj)⟩

/-! ## Symmetry, positivity -/

def detPos : Set M := {H | 0 < H.det}
theorem detPos_open : IsOpen detPos := isOpen_lt continuous_const Mat.continuous_det

def SymData (v : Data) : Prop := ∀ x, (v.1 x).Symm ∧ (v.2 x).Symm

namespace SymData

variable {v w : Data}

theorem zero : SymData 0 := fun _ => ⟨Mat.Symm.zero, Mat.Symm.zero⟩

theorem add (hv : SymData v) (hw : SymData w) : SymData (v+w) :=
  fun x => ⟨(hv x).1.add (hw x).1, (hv x).2.add (hw x).2⟩

theorem sub (hv : SymData v) (hw : SymData w) : SymData (v-w) :=
  fun x => ⟨(hv x).1.sub (hw x).1, (hv x).2.sub (hw x).2⟩

theorem smul (hv : SymData v) (r : ℝ) : SymData (r • v) :=
  fun x => ⟨(hv x).1.smul r, (hv x).2.smul r⟩

theorem isotropic (f) : SymData (isotropic f) :=
  fun _ => ⟨Mat.Symm.one.smul _, Mat.Symm.zero⟩

theorem flat : SymData flatData := fun _ => ⟨Mat.Symm.one, Mat.Symm.zero⟩

end SymData

def symState : Submodule ℝ State where
  carrier := {s | SymData s.1}
  zero_mem' := SymData.zero
  add_mem' hs ht := SymData.add hs ht
  smul_mem' r _ hs := SymData.smul hs r

theorem sym_incAt (c : ℝ) (s) : SymData (incAt c s) ↔ s ∈ symState := by
  rw [incAt_apply]
  have h := (SymData.isotropic g1).smul (c * s.2)
  exact ⟨fun h' => by simpa using! h'.sub h, fun h' => SymData.add h' h⟩

theorem sym_fullAt (c : ℝ) (s) : SymData (fullAt c s) ↔ s ∈ symState := by
  rw [fullAt, ← sym_incAt c]
  exact ⟨fun h => by simpa using h.sub SymData.flat, SymData.flat.add⟩

def PosData (v : Data) : Prop := ∀ x, (v.1 x).PosDef ∧ (v.2 x).Symm

theorem PosData.sym {v} (h : PosData v) : SymData v :=
  fun x => ⟨(h x).1.symm, (h x).2⟩

/-- Stays uniformly near positive definite matrices
(the fields need not themselves be symmetric). -/
def SafePos (v : ℋ Data) := Stays v.1 {H | H.PosDef}

theorem safePos_std (c) {s : State} (hs : (states j).Has s) (hj : 12 ≤ j)
    (hp : PosData (fullAt c s)) : SafePos (fullAt c s) := by
  intro x
  by_cases hx : ordinary.Dom x 1
  · obtain ⟨y, hy⟩ := hx.exists_cv
    have hr := Ev.const_iff.mp (((RDom.const hs).sFullAt c).dataReg (by omega))
    exact ⟨_, (hp y).1, hy.post (hr y).1.continuousAt⟩
  refine ⟨Idm, Mat.PosDef.one, cv_of_diff ?_⟩
  have hd := ((RDom.const hs).sIncAt c).fst.weval (by omega) x
  change Cv (Idm + (incAt c s).1 x - Idm) 0
  simp_rw [add_sub_cancel_left]
  apply hd.cv_zero
  rw [cv_zero_iff]
  dominance only [hx, dom_len x]

theorem SafePos.det (hv : SafePos v) : Stays v.1 detPos := by
  intro x
  obtain ⟨H, hH, hc⟩ := hv x
  exact ⟨_, Mat.PosDef.det_pos hH, hc⟩

theorem SafePos.stable {c : ℝ} (hp : SafePos (fullAt c t))
    (hd : RTiny (states j) (s-t)) (hj : 12 ≤ j) :
    SafePos (fullAt c s) := by
  intro x
  obtain ⟨H, hH, hc⟩ := hp x
  refine ⟨_, hH, ?_⟩
  obtain ⟨a, ha, hd⟩ := hd.rate
  have hb : WDom .sup (j+2) 0 ((fullAt c s).1 - (fullAt c t).1) a := by
    apply ((hd.sIncAt c).fst.wmono le_rfl (by norm_num)).congr
    simp_rw [← fullAt_sub]
    exact Ev.all rfl
  have he : ordinary.Dom ((fullAt c s).1 x - (fullAt c t).1 x) a := by
    simpa using hb.weval (by omega) x
  have h := Tendsto.add (he.cv_zero ha) hc
  simpa using h

theorem SafePos.pos (hp : SafePos v) (hs : Ev (SymData v)) : Ev (PosData v) := by
  unfold PosData
  rw [Ev.forall_iff]
  intro x
  obtain ⟨H, hH, hc⟩ := hp x
  evt [hs, hc.ev (Mat.PosDef.eventually hH)] with hs h
  exact ⟨h (hs x).1, (hs x).2⟩

theorem pos_state {c : ℝ} (hp : SafePos (fullAt c s))
    (hs : Ev (s ∈ symState)) : Ev (PosData (fullAt c s)) :=
  hp.pos (hs.mono fun [_] h => (sym_fullAt ..).mpr h)

/-- Constraint solution in these coordinates. -/
structure Solution (t : State) (j : ℕ) : Prop where
  has : (states j).Has t
  pos : PosData (full t)
  solves : Φ t = 0

theorem Solution.lower {t : State} (ht : Solution t j) (hk : k ≤ j) :
    Solution t k :=
  ⟨((RDom.const ht.has).sMono hk).has_std, ht.pos, ht.solves⟩

/-- Bounded and in the safe region, at high order. -/
structure OK (j : ℕ) (s : ℋ State) : Prop where
  order : 12 ≤ j
  dom : SDom j s 1
  safe : SafePos (full s)

theorem OK.stable (ht : OK j t) (hd : RTiny (states j) (s-t)) : OK j s where
  order := ht.order
  dom := by simpa using hd.one.add ht.dom
  safe := ht.safe.stable hd ht.order

theorem Solution.ok {s : State} (hs : Solution s j) (hj : 12 ≤ j) : OK j s where
  order := hj
  dom := RDom.const hs.has
  safe := safePos_std _ hs.has hj hs.pos

/-! ## Principal and lower order terms -/

def readL : ((Fin 3 → Fin 3 → M) × (Fin 3 → M)) →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (∑ i, ∑ j, p.1 i j i j, fun i => ∑ j, p.2 j i j)
      map_add' := by
        intro p q
        ext
        all_goals simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib,
          Prod.mk_add_mk]
      map_smul' := by
        intro c p
        ext
        all_goals simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Prod.smul_mk, Finset.mul_sum] }

theorem L_isotropic {f : X 3 → ℝ} (x) (hf : CAt 2 f x) :
    L (isotropic f) x = (Elliptic.lap f x, 0) := by
  have e i j : pd i (pd j (isotropic f).1) x = pd i (pd j f) x • Idm :=
    pds_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight Idm) [i, j] hf
  have z i : pd i (isotropic f).2 x = 0 := pd_const _ _
  ext
  all_goals simp [L, e, z, Idm, Mat.one, Elliptic.lap]

end AF

namespace RDom

theorem dataJet (hv : DataDom m j δ v a) (hj : 12 ≤ j) :
    WDom m (j+1) (δ - 1) (jet v) a :=
  (wpi (fun i => (hv.fst.wpder (by omega) i).wmono (by omega) le_rfl)).wpair hv.snd

theorem dataL (hv : DataDom m j δ v a) (hj : 12 ≤ j) :
    WDom m j (δ-2) (L v) a := by
  have h₁ i k : WDom m j (δ-2) (pd i (pd k v.1)) a :=
    ((hv.fst.wpder (by omega) k).wpder (by omega) i).wmono (by omega) (by linarith only)
  have h₂ i : WDom m j (δ-2) (pd i v.2) a :=
    (hv.snd.wpder (by omega) i).wmono (by omega) (by linarith only)
  exact ((wpi fun i => wpi (h₁ i)).wpair (wpi h₂)).wclm readL

theorem sLin (hs : SDom j s a) (hj : 12 ≤ j) : YDom j (lin s) a := by
  have h₁ : YDom j (L s.1) a :=
    (hs.fst.dataL hj).wmono le_rfl (by norm_num)
  let v : ℋ Y := (4 * s.2, 0)
  have hv : ordinary.Dom v a := by
    -- embed in left factor
    have hh : ordinary.Dom (4 * s.2) a := by dominance only [hs.sMass]
    exact hh.mono_left (Ev.all (fun [_] => by simp [v, Prod.norm_def]))
  apply (h₁.add (lap_g1_column hj hv)).congr
  have hr := (@iso_mass j a (4 * s.2) (by dominance only [hs.sMass]))
  evt [hs.fst.dataReg (by omega), hr.dataReg (by omega)] with hf hg
  funext x
  rw [lin, incAt_apply,
      HK.L_add (hf x).1 (hf x).2 (hg x).1 (hg x).2, L_smul,
      L_isotropic x (cAt₂ mass_profile_contDiff)]
  simp [v, Prod.smul_mk, mul_comm]

end RDom

namespace AF

theorem DataLoc.valJet (hv : DataLoc j v x a) (hj : 12 ≤ j) :
    LDom (j+1) (HK.valJet v) x a :=
  (hv.1.lower (by omega)).pair
    ((LDom.pi (f := fun i => pd i v.1) fun i =>
      (hv.1.pder (by omega) i).lower (by omega)).pair hv.2)

theorem DataLoc.L (hv : DataLoc j v x a) (hj : 12 ≤ j) :
    LDom j (HK.L v) x a := by
  have h₁ : LDom j (fun y i k => pd i (pd k v.1) y) x a :=
    LDom.pi (f := fun i y k => pd i (pd k v.1) y) fun i =>
      LDom.pi (f := fun k => pd i (pd k v.1)) fun k =>
        ((hv.1.pder (by omega) k).pder (by omega) i).lower (by omega)
  have h₂ : LDom j (fun y i => pd i v.2 y) x a :=
    LDom.pi (f := fun i => pd i v.2) fun i => (hv.2.pder (by omega) i).lower (by omega)
  exact (h₁.pair h₂).clm readL

/-! ### Renormalized nonlinear term -/

abbrev Arg := M × Polar

def argU : Set Arg := {p | p.1 ∈ detPos}
theorem argU_open : IsOpen argU := detPos_open.preimage continuous_fst

abbrev nonlin : Arg → Y := Function.uncurry (N 0)

theorem smooth_nonlin : COn ⊤ nonlin argU :=
  fun p hp => ContDiffAt.comp p (smooth_N hp 0 p.2)
    (contDiffAt_const.prodMk contDiffAt_id)

def arg (v : Data) (x : X 3) : Arg :=
  (v.1 x, bracket x ^ (2 : ℝ) • jet v x)

theorem nonlin_bump (c : ℝ) (p : Arg) : nonlin (p.1, c • p.2) = c^2 • nonlin p := by
  simpa only [mul_zero] using! N_dilate 0 c p.1 p.2

private theorem unscale (x : X 3) (y : Y) :
    y = bracket x ^ (-4 : ℝ) • (bracket x ^ (2 : ℝ)) ^ 2 • y := by
  rw [smul_smul, sq, ← Real.rpow_add (bracket_pos x), ← Real.rpow_add (bracket_pos x)]
  norm_num

def B (v : Data) (x : X 3) : Arg →L[ℝ] Y := fderiv ℝ nonlin (arg v x)

theorem nl_scaled (s x) :
    nl s x = bracket x ^ (-4 : ℝ) • nonlin (arg (full s) x) := by
  have h := unscale x (nonlin (valJet (full s) x))
  rw [← nonlin_bump] at h
  exact h

theorem low_scaled (v w : Data) (x) :
    low v w x = bracket x ^ (-4 : ℝ) • B v x (arg w x) := by
  have h := unscale x (fderiv ℝ nonlin (valJet v x) (valJet w x))
  rw [← fderiv_rescale_snd (Real.rpow_pos_of_pos (bracket_pos x) _).ne'
    (Eventually.of_forall (nonlin_bump _))] at h
  exact h

theorem stays_argU {f : ℋ (X 3 → Arg)} (hf : NiceW j f) (hj : 6 ≤ j)
    (hs : Stays (fun x => (f x).1) detPos) : Stays f argU := by
  intro x
  obtain ⟨H, hH, hc⟩ := hs x
  obtain ⟨p, hp⟩ := (hf.neval hj x).exists_cv
  have he := tendsto_nhds_unique (hp.post continuous_fst.continuousAt) hc
  subst H
  exact ⟨p, hH, hp⟩

end AF

namespace RDom

theorem dataArg (hv : DataDom m j δ v a) (hj : 12 ≤ j) :
    WDom m (j+1) (δ+1) (arg v) a :=
  (hv.fst.wmono (by omega) (by linarith only)).wpair
    ((hv.dataJet hj).wshift (by omega) 2 (by ring))

theorem gainY {f : ℋ Rhs} (h : WDom .sup j (-4) f a) :
    YDom j f a :=
  h.wloosen (by norm_num)

theorem yMono {f : ℋ Rhs} (h : YDom j f a) (hk : k ≤ j) :
    YDom k f a :=
  h.wmono hk le_rfl

end RDom

namespace AF.OK

theorem reg (hs : OK j s) : Ev (Reg (inc s) ∧ Reg (full s)) :=
  hs.dom.has.mono fun [_] h => states_reg h ((by decide : 6 ≤ 12).trans hs.order)

theorem valJetDiff (hs : OK j s) (ht : OK j t) :
    Ev (valJet (full s) - valJet (full t) = valJet (inc (s-t))) := by
  evt [hs.reg, ht.reg] with hs ht
  rw [← fullAt_sub]
  exact funext fun x =>
    (valJet_sub ((hs.2 x).1.lower (by decide)) ((ht.2 x).1.lower (by decide))).symm

theorem argDiff (hs : OK j s) (ht : OK j t) :
    Ev (arg (full s) - arg (full t) = arg (inc (s-t))) := by
  evt [hs.valJetDiff ht] with h
  funext x
  have e := congrFun h x
  rw [Pi.sub_apply, valJet, valJet, valJet, Prod.mk_sub_mk, Prod.mk.injEq] at e
  rw [Pi.sub_apply, arg, arg, arg, Prod.mk_sub_mk, ← smul_sub, e.1, e.2]

theorem staysVal (hs : OK j s) : Stays (valJet (full s)) argU := by
  have hj := hs.order
  have h := hs.dom.sFull
  have h' : NiceW (j+1) (valJet (full s)) :=
    (h.fst.wmono (by omega) le_rfl).wpair ((h.dataJet hj).wmono le_rfl (by norm_num))
  exact stays_argU h' (by omega) hs.safe.det

theorem nlLoc (hs : OK 12 s) (ht : OK 12 t) (hj : 12 ≤ j)
    (ls : DataLoc j (full s) x 1) (lt : DataLoc j (full t) x 1)
    (ld : DataLoc j (inc (s-t)) x a) :
    LDom (j+1) (nl s - nl t) x a := by
  exact (ls.valJet hj).comp_diff_open (lt.valJet hj)
    ((ld.valJet hj).congr ((hs.valJetDiff ht).mono fun [_] h => h.symm))
    hs.staysVal ht.staysVal argU_open smooth_nonlin (by omega)

/-! ### Weighted nonlinear estimates via the scaled argument -/

theorem sArg (hs : OK j s) : NiceW (j+1) (arg (full s)) := by
  have hj := hs.order
  have hs := hs.dom
  change NiceW _ (fun x => ((full s).1 x, bracket x ^ (2 : ℝ) • jet (full s) x))
  simp_rw [jet_full]
  exact (hs.sFull.fst.wmono (by omega) le_rfl).wpair
    ((hs.sInc.dataJet hj).wshift (by omega) 2 (by norm_num))

theorem staysArg (hs : OK j s) : Stays (arg (full s)) argU :=
  stays_argU hs.sArg (by have := hs.order; omega) hs.safe.det

theorem sArgDiff (hs : OK j s) (ht : OK j t) (hd : SDom j (s-t) a) :
    WDom .sup (j+1) 0 (arg (full s) - arg (full t)) a :=
  ((hd.sInc.dataArg hs.order).wmono le_rfl (by norm_num)).congr
    ((hs.argDiff ht).mono fun [_] h => h.symm)

theorem sNlDiff (hs : OK j s) (ht : OK j t) (hd : SDom j (s-t) a) :
    WDom .sup (j+1) (-4) (nl s - nl t) a := by
  have hj := hs.order
  have h := hs.sArg.wcomp_diff_open ht.sArg (hs.sArgDiff ht hd) hs.staysArg ht.staysArg
    argU_open smooth_nonlin (by omega)
  apply (h.wshift (by omega) (-4) (by ring)).congr
  apply Ev.all
  intro
  funext x
  rw [Pi.sub_apply, nl_scaled, nl_scaled, smul_sub]

theorem sB (hs : OK j s) : NiceW (j+1) (B (full s)) :=
  hs.sArg.wcomp_open hs.staysArg argU_open
    (fun p hp => (smooth_nonlin p hp).fderiv_right (by simp))
    (Nat.le_succ_of_le hs.order)

theorem sDataLow (hs : OK j s)
    (hv : DataDom m j δ v a) :
    WDom m (j+1) (δ-3) (low (full s) v) a := by
  have hj := hs.order
  have h := (hv.dataArg hj).napply hs.sB (by omega)
  apply (h.wshift (by omega) (-4) (by ring)).congr
  exact Ev.all (funext fun x => (low_scaled _ _ x).symm)

theorem sLow (hs : OK j s)
    (ht : SDom j t a) :
    WDom .sup (j+1) (-4) (low (full s) (inc t)) a :=
  (hs.sDataLow ht.sInc).wmono le_rfl (by norm_num)

theorem sD (hs : OK j s)
    (ht : SDom j t a) : YDom j (D s t) a :=
  (ht.sLin hs.order).add ((hs.sLow ht).gainY.yMono (by omega))

theorem sStrict {u : ℋ State} (hs : OK j s) (ht : OK j t)
    (hu : OK j u) (hd : SDom j (s-t) a)
    (hsu : SDom j (s-u) b) (htu : SDom j (t-u) b) :
    YDom j (Φ s - Φ t - D u (s-t)) (a*b) := by
  have hj := hs.order
  have h := hs.sArg.wstrict ht.sArg hu.sArg (hs.sArgDiff ht hd)
    (hs.sArgDiff hu hsu) (ht.sArgDiff hu htu)
    hs.staysArg ht.staysArg hu.staysArg argU_open smooth_nonlin (by omega)
  refine ((h.wshift (by omega) (-4) (by ring)).gainY.yMono (by omega)).congr ?_
  evt [hs.reg, ht.reg, hs.argDiff ht] with rs rt de
  rw [D_eq, lin_sub rs.1 rt.1, Φ_eq, Φ_eq]
  funext x
  simp only [Pi.sub_apply, Pi.add_apply]
  have e := congrFun de x
  rw [Pi.sub_apply] at e
  rw [nl_scaled, nl_scaled, low_scaled _ _ x, B, e, smul_sub, smul_sub]
  abel

end AF.OK

namespace AF

theorem Reg.dphi_add {u v : Data} (hu : Reg u) (hv : Reg v) (w : Data) :
    dphi 0 w (u+v) = dphi 0 w u + dphi 0 w v :=
  funext fun x => HK.dphi_add _ _ (hu x).1 (hu x).2 (hv x).1 (hv x).2

theorem dphi_smul (r : ℝ) (u w : Data) :
    dphi 0 w (r • u) = r • dphi 0 w u :=
  funext fun _ => HK.dphi_smul ..

theorem D_linear {s : State} (hs : OK j s) :
    (states j).BLinear (sources j) (D s) where
  bounded := RawSpace.bounded_of_dom _ _ fun _ _ => hs.sD
  add hu hv := by
    have hj : 6 ≤ j := (by decide : 6 ≤ 12).trans hs.order
    rw [D, map_add, (states_reg hu hj).1.dphi_add (states_reg hv hj).1]
    rfl
  smul r _ _ := by rw [D, map_smul, dphi_smul]; rfl

theorem lin_add {u v} (hu : (states 12).Has u) (hv : (states 12).Has v) :
    lin (u+v) = lin u + lin v := by
  rw [← sub_eq_iff_eq_add, ← lin_sub (states_reg ((states 12).add hu hv) (by decide)).1
    (states_reg hv (by decide)).1, add_sub_cancel_right]

/-! ### From potentials to data -/

open Global.Elliptic

abbrev G := Fin 3 → Y

def grad (p : Rhs) (x : X 3) : G := fun i => pd i p x

def z0 : Y →L[ℝ] M := (ContinuousLinearMap.fst ℝ _ _).smulRight Idm

def z1 : G →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g i j => (g i).2 j + (g j).2 i - Idm i j * ∑ k, (g k).2 k
      map_add' := by
        intro g h
        ext
        simp only [Pi.add_apply, Prod.snd_add, Finset.sum_add_distrib, mul_add]
        abel
      map_smul' := by
        intro c g
        ext
        simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
        ring }

theorem z1_apply (g) (i j) :
    z1 g i j = (g i).2 j + (g j).2 i - Idm i j * ∑ k, (g k).2 k := rfl

/-- Potential to data; L ◦ Z = Laplacian. -/
def Z (p : Rhs) : Data :=
  (fun x => z0 (p x), fun x => z1 (grad p x))

theorem sym_Z (p : Rhs) : SymData (Z p) := by
  intro x
  constructor
  · exact Mat.Symm.one.smul _
  · intro i j
    change z1 _ i j = z1 _ j i
    rw [z1_apply, z1_apply, add_comm, Idm, Mat.Symm.one i j]

def zk : G →L[ℝ] Polar :=
  (ContinuousLinearMap.pi fun i => z0.comp (ContinuousLinearMap.proj i)).prod z1

theorem jet_Z {p : Rhs} (hp : DifferentiableAt ℝ p x) :
    jet (Z p) x = zk (grad p x) :=
  Prod.ext (funext fun i => pd_clm i z0 hp) rfl

theorem L_Z {p : Rhs} (hp : CAt 2 p x) : L (Z p) x = lap p x := by
  have hh i k : pd i (pd k (Z p).1) x = (pd i (pd k p) x).1 • Idm :=
    pds_clm z0 [i, k] hp
  have hk i : pd i (Z p).2 x = z1 (fun k => pd i (pd k p) x) := by
    have hd k := (hp.pd k (l := 1) le_rfl).diff1
    refine (pd_clm i z1 (show DifferentiableAt ℝ (grad p) x from
      differentiableAt_pi.mpr hd)).trans ?_
    exact congrArg z1 (pd_pi i hd)
  ext i
  · simp [L, hh, Idm, Mat.one, lap, Prod.fst_sum]
  · simp only [L, lap, hk, z1_apply]
    simp [Idm, Mat.one, Finset.sum_sub_distrib, Finset.sum_add_distrib, pd_comm _ i hp,
      Prod.snd_sum]

theorem Z_add {p q : Rhs} (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    Z (p+q) = Z p + Z q := by
  have e x : grad (p+q) x = grad p x + grad q x :=
    funext fun i => pd_add i (hp x) (hq x)
  apply Prod.ext
  · exact funext fun _ => map_add _ _ _
  · exact funext fun x => (congrArg z1 (e x)).trans (map_add _ _ _)

theorem Z_smul (c : ℝ) (p : Rhs) : Z (c • p) = c • Z p := by
  have e x : grad (c • p) x = c • grad p x := by
    funext i
    change fderiv ℝ (c • p) x _ = _
    rw [fderiv_const_smul_field]
    rfl
  apply Prod.ext
  · exact funext fun x => map_smul z0 c (p x)
  · exact funext fun x => (congrArg z1 (e x)).trans (map_smul _ _ _)

end AF

theorem RDom.z (hj : 12 ≤ j) {p : ℋ Rhs}
    (hp : WDom m (j+2) δ p a) : DataDom m j δ (Z p) a := by
  have hg : WDom m (j+1) (δ - 1) (grad p) a :=
    wpi fun i => (hp.wpder (by omega) i).wmono (by omega) le_rfl
  exact (hp.wclm z0).prod (hg.wclm z1)

theorem LDom.z (hj : 12 ≤ j) {p : ℋ Rhs}
    (hp : LDom (j+2) p x a) : DataLoc j (Z p) x a := by
  have hg : LDom (j+1) (grad p) x a :=
    pi (f := fun i => pd i p) fun i => (hp.pder (by omega) i).lower (by omega)
  exact ⟨hp.clm z0, hg.clm z1⟩

namespace AF

variable (q : Decay)

theorem zpot_linear :
    (space .l2 12 (q.d-2) Y).BLinear (dataSpace .l2 12 q.d) (fun f => Z (q.pot f)) where
  bounded := RawSpace.bounded_of_dom _ _ fun _ _ h => (q.pot_low h).z le_rfl
  add hf hg := by
    rw [map_add]
    exact Z_add (fun x => (q.pot_cAt hf x).diff (by decide))
      (fun x => (q.pot_cAt hg x).diff (by decide))
  smul c _ _ := by rw [map_smul, Z_smul]

/-- Z ◦ potential, extended as an algebraic linear map. -/
def zpot : Rhs →ₗ[ℝ] Data := (zpot_linear q).lin

theorem zpot_eq {f : Rhs} (hf : (space .l2 12 (q.d-2) Y).Has f) :
    zpot q f = Z (q.pot f) :=
  (zpot_linear q).lin_eq hf

theorem zpot_dom (hj : 12 ≤ j) {f : ℋ Rhs} (hf : WDom .l2 j (q.d-2) f a) :
    DataDom .l2 j q.d (zpot q f) a :=
  ((q.pot_dom hj hf).z hj).congr
    ((hf.wmono hj le_rfl).has.mono fun [_] h => (zpot_eq q h).symm)

theorem zpot_L {f : Rhs} (hf : (space .l2 12 (q.d-2) Y).Has f) :
    L (zpot q f) = f - fun x => Elliptic.lap g1 x • q.moment f := by
  rw [zpot_eq q hf, ← q.lap_pot hf]
  exact funext fun x => L_Z (q.pot_cAt hf x)

theorem zpot_good {f} (hf : (space .l2 12 (q.d-2) Y).Has f) :
    Reg (zpot q f) ∧ SymData (zpot q f) := by
  refine ⟨Ev.const_iff.mp ((zpot_dom q le_rfl (RDom.const hf)).dataReg (by decide)), ?_⟩
  rw [zpot_eq _ hf]
  exact sym_Z _

theorem strong_exp : Decay.strong.d - 2 = -7/2 := by norm_num [Decay.d]

/-- A state column can have a mass variation. -/
def Column (u : State) := u ∈ symState ∧ ∀ j, (states j).Has u

abbrev S0 := states 12
abbrev Y0 := sources 12

/-- No cokernel obstructions from smooth variations. -/
def FullRange (s : State) :=
  ∀ T : Rhs →ₗ[ℝ] ℝ, Y0.Bounded (RawSpace.flat ℝ) T →
    (∀ u, Column u → T (D s u) = 0) →
    ∀ f, Y0.Has f → T f = 0

/-! ### Weak to strong -/

abbrev weakY (j : ℕ) := space .l2 j (Decay.weak.d - 2) Y

section
variable {s : State}

/-- Linearized equation error of `zpot` at the weak weight.
It gains enough decay to belong to the strong source space. -/
def error (s : State) (f : Rhs) : Rhs :=
  dphi 0 (full s) (zpot .weak f) - f

theorem error_dom (hs : OK j s)
    {f : ℋ Rhs} (hf : RDom (weakY j) f a) :
    YDom j (error s f) a := by
  have hj := hs.order
  have hd := hs.sDataLow (zpot_dom .weak hj hf)
  apply (hd.wmono (by omega) (by norm_num [Decay.d])).congr
  evt [(hf.wmono hj le_rfl).has] with h
  change _ = L (zpot .weak f) + low (full s) (zpot .weak f) - f
  rw [zpot_L _ h, Decay.weak_moment]
  funext x
  simp

theorem err_linear (hs : OK 12 s) : (weakY 12).BLinear Y0 (error s) where
  bounded := RawSpace.bounded_of_dom _ _ fun _ _ => error_dom hs
  add hf hg := by
    rw [error, error, error, map_add, (zpot_good _ hf).1.dphi_add (zpot_good _ hg).1]
    abel
  smul r _ _ := by rw [error, error, map_smul, dphi_smul, smul_sub]

end

end AF

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

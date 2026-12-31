module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AF.Density
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFCorrection
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
Encoding physical AF data as states. This involves pointwise nonlinear maps with the correct
linearization for the mass tail. They preserve the relevant weighted and local estimates.

`Valid.solution`, `Valid.chart`: AF solution → solution & chart on the state side.
`Valid.approx_raw`: smooth approximation (allowing a little mass variation).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set Gauge AFWeight AF Global.HK
open AFData (g1 mass_profile_contDiff)
open scoped Accelerate FastAdditive AF.FastFD Topology ContDiff

variable {j k : ℕ} {x : X 3} {a : ℋ ℝ}

namespace AF

/-- Convert full data to state coordinates with mass coefficient c. -/
def pack (c : ℝ) (v : Data) (m : ℝ) : State :=
  ((fun x => v.1 x - (1 + c * m * g1 x) • Idm, v.2), m)

theorem full_pack (c v m) : fullAt c (pack c v m) = v := by
  refine Prod.ext (funext fun x => ?_) (fullAt_snd ..)
  rw [fullAt_fst]
  dsimp [pack]
  rw [add_smul, one_smul]
  abel

/-- Pointwise change of variables. -/
structure Codec (c d : ℝ) where
  H : M → M
  K : M → M → M
  smoothH : COn ⊤ H detPos
  smoothK (h) (hp : h ∈ detPos) (k) : CAt ⊤ (Function.uncurry K) (h, k)
  smulK (h k) (r : ℝ) : K h (r • k) = r • K h k
  idH : H Idm = Idm
  coeff : fderiv ℝ H Idm (c • Idm) = d • Idm

namespace Codec

variable {c d : ℝ} (p : Codec c d)

def field (v : Data) : Data :=
  (fun x => p.H (v.1 x), fun x => p.K (v.1 x) (v.2 x))

def state (s : State) : State :=
  pack d (p.field (fullAt c s)) s.2

/-- K is homogeneous in its second variable, hence given by this linear map. -/
def op (h : M) : M →L[ℝ] M :=
  (fderiv ℝ (Function.uncurry p.K) (h, 0)).comp (ContinuousLinearMap.inr ..)

theorem smooth_op : COn ⊤ p.op detPos := by
  intro h hp
  exact (((p.smoothK h hp 0).fderiv_right (m := ∞) (by simp)).comp h
    (contDiffAt_id.prodMk contDiffAt_const)).clm_comp contDiffAt_const

theorem op_apply {h} (hp : h ∈ detPos) (k) : p.op h k = p.K h k := by
  have hk (u : M) : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hd := ((p.smoothK h hp ((0:ℝ) • k)).diff le_top).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const 0 h).prodMk (hk k))
  simp only [Function.comp_def, Function.uncurry, p.smulK, zero_smul] at hd
  exact hd.unique (hk _)

theorem state_zero : p.state 0 = 0 := by
  have hk (h) : p.K h 0 = 0 := by simpa using p.smulK h 0 0
  simp [state, field, pack, fullAt, flatData, p.idH, hk, ← Pi.zero_def]

theorem eK {h g} (hh : h ∈ detPos) (hg : g ∈ detPos) (k l) :
    p.op h (k-l) + (p.op h - p.op g) l = p.K h k - p.K g l := by
  rw [map_sub, sub_apply, p.op_apply hh k, p.op_apply hg]
  abel

/-- Remainder of H difference decomposed into a second-order error and
the linearization on the input remainder. -/
theorem eH (s t : State) (x) :
    (p.H ((fullAt c s).1 x) - p.H ((fullAt c t).1 x) -
      fderiv ℝ p.H Idm ((fullAt c s).1 x - (fullAt c t).1 x))
      + fderiv ℝ p.H Idm (s.1.1 x - t.1.1 x) =
      (p.state s - p.state t).1.1 x := by
  have e : (fullAt c s).1 x - (fullAt c t).1 x =
      (s.1.1 x - t.1.1 x) + ((s.2 - t.2) * g1 x) • c • Idm := by
    change (fullAt c s - fullAt c t).1 x = _
    rw [fullAt_sub, incAt_fst, smul_smul, mul_assoc, mul_comm c]
    rfl
  rw [e, map_add, map_smul, p.coeff]
  dsimp [state, pack, field]
  module

/-- The global estimate. For the second component, treat as multiplication by `op`,
using ample decay of the other factor K-input in the product difference. -/
theorem dom_diff (hj : 12 ≤ j) {s t : ℋ State}
    (hs : SDom j s 1) (ht : SDom j t 1) (hd : SDom j (s-t) a)
    (ps : Stays (fullAt c s).1 detPos) (pt : Stays (fullAt c t).1 detPos) :
    SDom j (p.state s - p.state t) a := by
  have ns := (hs.sFullAt c).fst
  have nt := (ht.sFullAt c).fst
  have df : WDom .sup (j+2) (-1) ((fullAt c s).1 - (fullAt c t).1) a :=
    (hd.sIncAt c).fst.congr (Ev.all (congrArg Prod.fst (fullAt_sub ..).symm))
  refine RDom.prod (RDom.prod ?_ ?_) hd.snd
  · have pf {z : ℋ State} (hz : SDom j z 1) :
        WDom .sup (j+2) (-1) ((fullAt c z).1 - fun _ => Idm) 1 :=
      (hz.sIncAt c).fst.congr (Ev.all (congrArg Prod.fst (add_sub_cancel_left _ _).symm))
    have h := ns.wstrict nt (RDom.wconst' Idm _) df (pf hs) (pf ht) ps pt
      (fun _ => ⟨_, det_id, cv_const⟩) detPos_open p.smoothH (by omega)
    simp only [mul_one] at h
    exact ((h.wloosen (by norm_num)).add (hd.fst.fst.wclm _)).congr
      (Ev.all (funext (p.eH s t)))
  · have nj : j+1 ≤ j+2 := by omega
    have h₁ := hd.fst.snd.napply ((ns.wcomp_open ps detPos_open p.smooth_op
      (by omega)).wmono nj le_rfl) (by omega)
    have h₂ := ht.fst.snd.wapply ((ns.wcomp_diff_open nt df ps pt detPos_open
      p.smooth_op (by omega)).wmono nj (show (-1:ℝ) ≤ 0 by norm_num)) (by omega)
    simp only [add_zero, one_mul] at h₂
    apply (h₁.add h₂).congr
    evt [ps.mem detPos_open, pt.mem detPos_open] with hs' ht'
    funext x
    dsimp [state, pack, field]
    rw [fullAt_snd, fullAt_snd]
    exact p.eK (hs' x) (ht' x) ..

theorem dom (hj : 12 ≤ j) {s : ℋ State}
    (hs : SDom j s 1) (ps : Stays (fullAt c s).1 detPos) :
    SDom j (p.state s) 1 := by
  simpa only [p.state_zero, sub_zero] using p.dom_diff hj hs RDom.zero (by simpa) ps (by
    simp only [fullAt, map_zero, add_zero]
    exact fun _ => ⟨_, det_id, cv_const⟩)

theorem loc {v : ℋ Data} (hj : 12 ≤ j)
    (hv : DataLoc j v x 1) (pv : Stays v.1 detPos) :
    DataLoc j (p.field v) x 1 := by
  refine ⟨hv.1.comp_open pv detPos_open p.smoothH (by omega), ?_⟩
  have h := hv.2.bil ((hv.1.comp_open pv detPos_open p.smooth_op
    (by omega)).lower (by omega)) (by omega) (ContinuousLinearMap.apply ..)
  simp only [one_mul] at h
  exact h.congr ((pv.mem detPos_open).mono (fun [_] hp => funext fun y => p.op_apply (hp y) _))

theorem loc_diff {v w : ℋ Data} (hj : 12 ≤ j)
    (hv : DataLoc j v x 1) (hw : DataLoc j w x 1)
    (hd : DataLoc j (v-w) x a) (pv : Stays v.1 detPos) (pw : Stays w.1 detPos) :
    DataLoc j (p.field v - p.field w) x a := by
  refine ⟨hv.1.comp_diff_open hw.1 hd.1 pv pw detPos_open p.smoothH (by omega), ?_⟩
  have h₁ := hd.2.bil ((hv.1.comp_open pv detPos_open p.smooth_op
    (by omega)).lower (by omega)) (by omega) (ContinuousLinearMap.apply ..)
  have h₂ := hw.2.bil ((hv.1.comp_diff_open hw.1 hd.1 pv pw detPos_open p.smooth_op
    (by omega)).lower (by omega)) (by omega) (ContinuousLinearMap.apply ..)
  simp only [one_mul, mul_one] at h₁ h₂
  apply (h₁.add h₂).congr
  evt [pv.mem detPos_open, pw.mem detPos_open] with h g
  exact funext fun y => p.eK (h y) (g y) ..

end Codec

theorem trace_smul (h k : M) (r : ℝ) : h.trace (r • k) = r * h.trace k := by
  simp [Mat.trace, Finset.mul_sum, mul_left_comm]

theorem encK_smul (h k) (r : ℝ) : encK h (r • k) = r • encK h k := by
  simp [encK, trace_smul, mul_smul, ← smul_sub]

def enc : Codec 2 4 where
  H := encH
  K := encK
  smoothH _ hp := smooth_encH (ne_of_gt hp)
  smoothK _ hp k := smooth_encK (ne_of_gt hp) k
  smulK := encK_smul
  idH := enc_id
  coeff := by rw [map_smul, denc_id]; module

def dec : Codec 4 2 where
  H := decH
  K := decK
  smoothH _ hp := smooth_decH hp
  smoothK _ hp k := smooth_decK hp k
  smulK _ _ _ := by simp only [decK, Mat.smul_mm, Mat.mm_smul, trace_smul]; module
  idH := dec_id
  coeff := by rw [map_smul, ddec_id]; module

theorem PosData.encoded {v} (h : PosData v) : PosData (encode v) :=
  fun x => ⟨posDef_encH (h x).1, symm_encK (h x).1.1 (h x).2⟩

theorem PosData.decoded {v} (h : PosData v) : PosData (decode v) :=
  fun x => ⟨posDef_decH (h x).1, symm_decK (h x).1.1 (h x).2⟩

theorem PosData.inv {v} (h : PosData v) : decode (encode v) = v :=
  Prod.ext (funext fun x => decH_encH (h x).1.det_pos)
    (funext fun x => decK_encK (h x).1 _)

end AF

namespace AFData

def state (d : AFData) := pack 2 d.data d.mass

def encoded (d : AFData) := pack 4 (encode d.data) d.mass

theorem full_encoded (d : AFData) : full d.encoded = encode d.data :=
  full_pack ..

theorem state_has {d : AFData} :
    (states j).Has d.state ↔
      WMem (j+2) (-3/2) d.rem ∧ WMem (j+1) (-5/2) d.data.2 := by
  rw [show (-5/2:ℝ) = -3/2 - 1 by norm_num]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem full_state (d : AFData) : fullAt 2 d.state = d.data := full_pack ..

variable {d : AFData}

theorem Valid.has (h : d.Valid (j+2)) : (states j).Has d.state :=
  state_has.mpr ⟨h.remMem, h.kMem⟩

theorem Valid.positive (h : d.Valid j) : PosData d.data := fun x => ⟨h.pos x, h.symm x⟩

theorem Valid.safe (h : d.Valid (j+2)) (hj : 12 ≤ j) : SafePos d.data := by
  rw [← full_state d]
  apply safePos_std _ h.has hj
  rw [full_state]
  exact h.positive

theorem reg_of_state (h : (states j).Has d.state) (hj : 12 ≤ j) : Reg d.data := by
  rw [← full_state d]
  exact ((RDom.const h).sFullAt 2).dataReg (by omega) |> Ev.const_iff.mp

theorem Valid.phi_zero (h : d.Valid (j+2)) (hj : 12 ≤ j) :
    phi 0 (encode d.data) = 0 := by
  funext x
  obtain ⟨hh, hk⟩ := reg_of_state h.has hj x
  exact (phi_encode_eq_zero 0 (Eventually.of_forall h.positive) hh hk).mpr (h.constraints x)

theorem Valid.solution (h : d.Valid (j+2)) (hj : 12 ≤ j) :
    Solution d.encoded j where
  has := by
    have e : enc.state d.state = d.encoded := by
      rw [Codec.state, full_state]
      rfl
    rw [← e]
    exact (enc.dom hj (RDom.const h.has) (by rw [full_state]; exact (h.safe hj).det)).has_std
  pos := by rw [full_encoded]; exact h.positive.encoded
  solves := by rw [Φ, full_encoded]; exact h.phi_zero hj

theorem Valid.chart (h : d.Valid 14) (hm : d.mass ≠ 0) :
    Nonempty (Chart d.encoded) :=
  let ok := (h.solution le_rfl).ok le_rfl
  AF.chart ok (fullRange ok hm)

end AFData

namespace AF

def physical (s : State) : AFData := ⟨decode (full s), s.2⟩

variable {s : State}

theorem Solution.valid (h : Solution s j) (hj : 12 ≤ j) : (physical s).Valid (j+2) := by
  have hh : (states j).Has (physical s).state :=
    (dec.dom hj (h.ok hj).dom (h.ok hj).safe.det).has_std
  obtain ⟨hh, hk⟩ := AFData.state_has.mp hh
  refine ⟨hh, hk, fun x => (h.pos.decoded x).1, fun x => (h.pos.decoded x).2, fun x => ?_⟩
  obtain ⟨hh', hk'⟩ := (states_reg h.has (by omega)).2 x
  exact (phi_eq_zero 0 (Eventually.of_forall h.pos) hh' hk').mp (congrFun h.solves x)

theorem smooth_physical (h : ∀ j, Solution s j) : (physical s).Smooth :=
  fun j => ((h (max 12 j)).valid (by omega)).mono (by omega)

end AF

namespace AFData

variable {d : AFData}

theorem Valid.inv (h : d.Valid j) : physical d.encoded = d := by
  unfold physical
  rw [full_encoded, h.positive.inv]
  rfl

/-- Smooth approximation before fixing mass. -/
theorem Valid.approx_raw (h : d.Valid (j+2)) (hj : 12 ≤ j) (hm : d.mass ≠ 0)
    (hk : j ≤ k) {U K : Set (X 3)} (hu : IsOpen U) (hK : IsCompact K) (hsub : K ⊆ U)
    (hl : ∀ x ∈ U, DataLoc k d.data x 1) (ha : Cv a 0) (ha' : Ev (0 < a)) :
    ∃ z : ℋ AFData, Ev z.Smooth ∧ SDom j (z.state - d.state) a ∧
      ∀ x ∈ K, DataLoc k (z.data - d.data) x a := by
  obtain ⟨p⟩ := (h.mono (by omega)).chart hm
  have hk' := hj.trans hk
  have loc (x) (hx : x ∈ U) : DataLoc k (full d.encoded) x 1 := by
    rw [full_encoded]
    exact enc.loc hk' (hl x hx) (h.safe hj).det
  have sol := h.solution hj
  obtain ⟨s, hs, hd, hl'⟩ := p.approx hj sol hk hu loc hK hsub ha ha'
  have ot := sol.ok hj
  have os := ot.stable (hd.tiny ha)
  refine ⟨physical s, hs.mono (fun [_] => smooth_physical), ?_, ?_⟩
  · rw [← h.inv]
    exact dec.dom_diff hj os.dom ot.dom hd os.safe.det ot.safe.det
  intro x hx
  rw [← h.inv]
  have hv := loc x (hsub hx)
  have hd' : DataLoc k (full s - full d.encoded) x a := by
    simp only [full, fullAt_sub]
    exact hl' x hx
  exact dec.loc_diff hk' (by simpa using (hd'.trans ha.dom).add hv) hv hd'
    os.safe.det ot.safe.det

end AFData

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

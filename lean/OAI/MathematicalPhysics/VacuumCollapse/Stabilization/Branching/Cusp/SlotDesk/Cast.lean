module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotTwistAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk.Flow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Wave slot casting

Supporting Hc4, V.F3.3–4. To fill in a periodic slot trajectory given the
non-wave slots, solve an affine periodic ODE in the wave fibers. Uniqueness
for ancient differences (with margin) implies exactly the invertibilities
needed, including for twists in the variational problem.

We also give smooth casting operators on a sliding window, in continuous
read spaces (used for uniform estimates).

-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Set Filter SmoothBranching.Weyl Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

open Band ContinuousLinearMap

variable {θ : Turf} {n : ℕ}

local notation "W" => WaveSlots θ

/-- Replace the wave slots. -/
def write (a : Lens θ n) (x : W) : Lens θ n := (a.r,(a.q.frame,x),a.g)

/--
Architecture properties needed here. In `rigid`, two entire solutions are
compared above the same periodic prepared background. No periodicity or
bounds on either solution's wave slots.
-/
class Lattice [Engine] : Prop where
  affine {θ : Turf} (hθ : θ.Valid) {a : Readout θ} (ha : a.Fine)
      (x y : WaveSlots θ) (c : ℝ) :
    cook (write a (x + c • (y - x))) =
      cook (write a x) + c • (cook (write a y) - cook (write a x))
  rigid {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P} (hi : i.Prepared P)
      {f g : ℝ → WaveSlots θ} (hf : (i.setWave f).Law univ)
      (hg : (i.setWave g).Law univ) {t : ℝ} (hb : Past (f-g) i.margin t) :
    f t = g t

namespace Casting
open Stabilization

section
open scoped SmoothBranching.Ultra.UPar

/-! ### Fiber algebra -/

def writeL : Lens θ n × W →L[ℝ] Lens θ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => write x.1 x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def wipe : Lens θ n →L[ℝ] Lens θ n := writeL.comp (inl ℝ _ _)

def pin : W →L[ℝ] Lens θ n := writeL.comp (inr ℝ _ _)

def wave : Slots θ →L[ℝ] W := snd ℝ _ _

variable {a : Lens θ n}

theorem fine_write (ha : a.Fine) (x : W) : (write a x).Fine :=
  ⟨ha.bright,ha.ok,ha.good⟩

theorem write_self (a : Lens θ n) : write a (wave a.q) = a := rfl

def background (i : Input θ) : ℝ → Readout θ := (i.setWave 0).lens (depth θ)

theorem inject_lens (i : Input θ) (f : ℝ → W) (t : ℝ) :
    i.dlens ((0 : Input θ).setWave f) n t = pin (f t) := by
  rw [Input.dlens]
  change (_, _, jar n (fun _ : V 4 => (0 : Aux)) _ + (jar _ _ _).step (ptL (0 : Slot θ.a))) = _
  rw [map_zero,Jar.jar_zero, zero_add, Jar.step]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  rfl

variable {i v : Input θ} {P : ℝ}

theorem margin_pos (hθ : θ.Valid) (h : i.Prepared P) : 0 < i.margin := by
  have : 0 < θ.α := by upar at hθ.tower
  exact mul_pos (mul_pos (by norm_num) this) h.bright.valid.κ_pos

theorem fine_bg (h : i.Prepared P) (t) : (background i t).Fine :=
  fine_write (a := i.lens (depth θ) t) (h.toFine.lens (mem_univ _)) 0

theorem per_bg (h : i.Prepared P) : Function.Periodic (background i) P := by
  intro t
  have e : i.lens (depth θ) (t+P) = i.lens (depth θ) t := by
    rw [← Input.lens_shift, h.periodic.shift_eq]
  exact congrArg (fun a => wipe a) e

theorem cont_lens (hθ : θ.Valid) (h : i.Base univ)
    (hq : Continuous i.q) : Continuous (i.lens (depth θ)) := by
  have hr := Pencil.room6 hθ
  refine continuous_iff_continuousAt.mpr fun t =>
    (Input.cd_lens (k := 0) ((h.reg.of_le ?_).tip (mem_univ t)) ?_).continuousAt
  · omega
  · rw [Nat.cast_zero]
    exact (contDiff_zero.mpr hq).contDiffAt

theorem cont_blank_q (h : i.FClass 2 univ) : Continuous (i.setWave 0).q := by
  have c : Continuous i.frame :=
    continuous_iff_continuousAt.mpr fun t => (h _ (mem_univ t)).continuousAt
  exact c.prodMk (continuous_const (y := (0 : W)))

theorem cont_bg (hθ : θ.Valid) (h : i.Prepared P) : Continuous (background i) :=
  cont_lens hθ (lamp_setWave h.toLamp 0).toBase (cont_blank_q h.fclass)

variable [Engine]

theorem cont_q (hl : i.Law univ) : Continuous i.q :=
  continuous_iff_continuousAt.mpr fun t => (hl _ (mem_univ t)).continuousAt

def fire (a : Readout θ) := wave (cook a)

def torch (a : Readout θ) : Readout θ →L[ℝ] W :=
  wave.comp (fderiv ℝ cook a)

def matrix (a : Readout θ) : End W := (torch a).comp pin

def A (i : Input θ) (t : ℝ) := matrix (background i t)

def B (i : Input θ) (t : ℝ) := fire (background i t)

/-- Source term in the variational equation with wave slot variation set to zero. -/
def D (i v : Input θ) (t : ℝ) := wave (i.dfield (v.setWave 0) t)

def wipeInput : Input θ →ₗ[ℝ] Input θ where
  toFun j := j.setWave 0
  map_add' := by
    intro x y
    have e : ((x+y).setWave 0).q = (x.setWave 0).q + (y.setWave 0).q :=
      funext fun _ => Prod.ext rfl (zero_add _).symm
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e))
  map_smul' := by
    intro c x
    have e : ((c • x).setWave 0).q = c • (x.setWave 0).q :=
      funext fun _ => Prod.ext rfl (smul_zero _).symm
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e))

def DL (i : Input θ) : Input θ →ₗ[ℝ] (ℝ → W) :=
  LinearMap.pi fun t => wave.toLinearMap.comp ((LinearMap.proj t).comp
    (i.dfield.comp wipeInput))

def DC (i : Input θ) (v : Cx (Input θ)) : Cx (ℝ → W) :=
  Cx.map (DL i) v

theorem per_A (h : i.Prepared P) : Function.Periodic (A i) P :=
  fun t => congrArg matrix (per_bg h t)

theorem per_B (h : i.Prepared P) : Function.Periodic (B i) P :=
  fun t => congrArg fire (per_bg h t)

variable [LocatorAPI] {b : Readout θ}

theorem cd_torch (hθ : θ.Valid) (hb : b.Fine) : ContDiffAt ℝ ∞ torch b :=
  contDiffAt_const.clm_comp (cd_dcook hθ hb)

theorem cd_matrix (hθ : θ.Valid) (hb : b.Fine) : ContDiffAt ℝ ∞ matrix b :=
  (cd_torch hθ hb).clm_comp contDiffAt_const

theorem cd_fire (hθ : θ.Valid) (hb : b.Fine) : ContDiffAt ℝ ∞ fire b :=
  wave.contDiff.comp_contDiffAt _ (LocatorAPI.smooth hθ hb)

theorem cont_A (hθ : θ.Valid) (h : i.Prepared P) : Continuous (A i) :=
  continuous_iff_continuousAt.mpr fun t =>
    (cd_matrix hθ (fine_bg h t)).continuousAt.comp (cont_bg hθ h).continuousAt

theorem cont_B (hθ : θ.Valid) (h : i.Prepared P) : Continuous (B i) :=
  continuous_iff_continuousAt.mpr fun t =>
    (cd_fire hθ (fine_bg h t)).continuousAt.comp (cont_bg hθ h).continuousAt

/-! ### The twisted source -/

omit [Engine] [LocatorAPI] in
theorem var_tip (hθ : θ.Valid) (hv : v.Class (buffer θ) univ) (i : Input θ) (t) :
    ContDiffAt ℝ (depth θ) (v.setWave 0).g (i.tip t) := by
  have hr := Pencil.room6 hθ
  have hc := hv.of_le (show depth θ ≤ buffer θ by omega)
  exact (hc.s.at (mem_univ _)).prodMk (hc.u.at (mem_univ _))

theorem D_eq (hθ : θ.Valid) (hv : v.Class (buffer θ) univ) (i : Input θ) (t) :
    D i v t = torch (i.lens (depth θ) t) (i.dlens (v.setWave 0) (depth θ) t) := by
  rw [D, LocatorAPI.dfield (var_tip hθ hv i t)]
  rfl

theorem D_shift (hθ : θ.Valid) (h : i.Prepared P)
    (hv : v.Class (buffer θ) univ) (t) :
    D i v (t+P) = DL i (v.shift P) t := by
  rw [D, ← Input.dfield_shift i (v.setWave 0) P t (var_tip hθ hv i _), h.periodic.shift_eq]
  rfl

theorem cont_D (hθ : θ.Valid) (h : i.Prepared P) (hl : i.Law univ)
    (hv : i.DLamp v univ) : Continuous (D i v) := by
  have hr := Pencil.room6 hθ
  have hc t : ContDiffAt ℝ ((0:ℕ) : ℕ∞ω) (i.dfield (v.setWave 0)) t := by
    apply cd_dfield hθ h.toFine (h.reg.of_le (by omega)) _
      (setQ_class (hv.reg.of_le (by omega)) (fun t => (v.frame t, (0 : W)))) _ (mem_univ _)
    · intro _ _
      rw [Nat.cast_zero]
      exact (contDiff_zero.mpr (cont_q hl)).contDiffAt
    · intro _ _
      rw [Nat.cast_zero]
      exact (contDiff_zero.mpr (cont_blank_q hv.fclass)).contDiffAt
  exact wave.continuous.comp (continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt)

variable [Lattice]

/-! ### Wave equations -/

theorem increment (hθ : θ.Valid) (hb : b.Fine) (x y : W) :
    matrix (write b x) (y-x) = fire (write b y) - fire (write b x) := by
  have hd := (writeL (θ:=θ) (n:=depth θ)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ b).prodMk (hd_line x (y-x)))
  change HasDerivAt (fun c => write b (x + c • (y-x))) (pin (y-x)) 0 at hd
  have hh := (LocatorAPI.smooth hθ (fine_write hb x)).slotHD hd (by simp)
  simp_rw [Lattice.affine hθ hb] at hh
  have e := congrArg wave (hh.unique (hd_line ..))
  rw [map_sub wave] at e
  exact e

theorem fire_write (hθ : θ.Valid) (hb : b.Fine) (x : W) :
    fire (write b x) = matrix (write b 0) x + fire (write b 0) := by
  have h := increment hθ hb 0 x
  rw [sub_zero] at h
  exact sub_eq_iff_eq_add.mp h.symm

theorem matrix_write (hθ : θ.Valid) (hb : b.Fine) (x : W) :
    matrix (write b x) = matrix (write b 0) := by
  apply ContinuousLinearMap.ext
  intro z
  have h := increment hθ hb x (z+x)
  rw [fire_write hθ hb (z+x),fire_write hθ hb x,map_add] at h
  simpa using h

theorem rate (hθ : θ.Valid) (h : i.Prepared P) (f : ℝ → W) (t) :
    wave ((i.setWave f).field t) = A i t (f t) + B i t := by
  rw [LocatorAPI.field]
  exact fire_write hθ (fine_bg h t) (f t)

theorem linear (hθ : θ.Valid) (h : i.Prepared P) (f : ℝ → W) (t) :
    wave (i.dfield ((0 : Input θ).setWave f) t) = A i t (f t) := by
  rw [LocatorAPI.dfield, inject_lens]
  · change matrix (write (background i t) (i.wave t)) (f t) = _
    rw [matrix_write hθ (fine_bg h t)]
    rfl
  · exact contDiffAt_const (c := (0 : Aux))

omit [Engine] [LocatorAPI] [Lattice] in
theorem add_w (v : Input θ) (f) :
    (0 : Input θ).setWave f + v.setWave 0 = v.setWave f := by
  simp [Input.setWave, Input.setQ, Input.r, Input.s, Input.u, Input.frame, Input.q, Slots.frame]
  funext _
  simp

theorem drate (hθ : θ.Valid) (h : i.Prepared P) (v : Input θ) (f : ℝ → W) (t) :
    wave (i.dfield (v.setWave f) t) = A i t (f t) + D i v t := by
  rw [← add_w v f, map_add, Pi.add_apply, map_add, linear hθ h]
  rfl

theorem law_iff (hθ : θ.Valid) (h : i.Prepared P) {f} :
    (i.setWave f).Law univ ↔ Solves (A i) (B i) f := by
  constructor
  · intro hl t
    rw [← rate hθ h]
    exact (hl _ (mem_univ t)).slotSnd
  · intro hs t ht
    have hd : HasDerivAt i.frame ((i.setWave f).field t).frame t := by
      rw [LocatorAPI.frame hθ (lamp_setWave h.toLamp f).toBase ht]
      exact h.framed _ ht
    have hw := hs t
    rw [← rate hθ h] at hw
    exact hd.prodMk hw

theorem solves_of_dlaw (hθ : θ.Valid) (h : i.Prepared P)
    (hl : i.DLaw v univ) : Solves (A i) (D i v) v.wave := by
  intro t
  rw [← drate hθ h]
  exact (hl _ (mem_univ t)).slotSnd

theorem dlaw_iff (hθ : θ.Valid) (h : i.Prepared P) (hv : i.DLamp v univ) {f} :
    i.DLaw (v.setWave f) univ ↔ Solves (A i) (D i v) f := by
  constructor
  · intro hl
    exact solves_of_dlaw hθ h hl
  · intro hs t ht
    have hd : HasDerivAt v.frame (i.dfield (v.setWave f) t).frame t := by
      rw [LocatorAPI.dframe hθ h.toBase (show (v.setWave f).Class _ _ from ⟨hv.reg.s,hv.reg.u⟩) ht]
      exact hv.dframed _ ht
    have hw := hs t
    rw [← drate hθ h] at hw
    exact hd.prodMk hw

/-! ### Stability -/

theorem stable (hθ : θ.Valid) (h : i.Prepared P) : Stable (A i) P i.margin := by
  have ha := cont_A hθ h
  refine ⟨h.pos,ha,per_A h, ?_⟩
  intro y t hd hb
  -- Extend the homogeneous solution.
  obtain ⟨x,hx,hxt⟩ := ivp ha continuous_zero t (y t)
  have dx s : HasDerivAt x (A i s (x s)) s := by simpa using hx s
  have ex : EqOn x y (Iic t) := unique_homogeneous_ode isPreconnected_Iic ha.continuousOn
    (fun _ _ => (dx _).hasDerivWithinAt) (fun _ h => (hd _ h).hasDerivWithinAt)
    self_mem_Iic hxt
  -- Write as difference of solutions.
  obtain ⟨f,hf,-⟩ := ivp ha (cont_B hθ h) t 0
  have hg : Solves (A i) (B i) (x+f) := by
    intro s
    rw [Pi.add_apply,map_add, add_assoc]
    exact (dx _).add (hf _)
  have hbg : Past (x+f-f) i.margin t := by
    obtain ⟨C,hC⟩ := hb
    rw [add_sub_cancel_right]
    exact ⟨C,fun s hs => ex hs ▸ hC s hs⟩
  have eq := Lattice.rigid hθ h ((law_iff hθ h).mpr hg) ((law_iff hθ h).mpr hf) hbg
  simpa [hxt] using eq

theorem clear (hθ : θ.Valid) (h : i.Prepared P) :
    Clear (A i) (.id ℝ _) P := by
  have hz : Real.exp (-i.margin * P) ≤ |(1:ℝ)| := by
    rw [abs_one, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (margin_pos hθ h).le) h.pos.le
  simpa only [one_smul] using (stable hθ h).real hz

/-! ### Solvers -/

theorem cast (hθ : θ.Valid) (h : i.Prepared P) : ∃! f, i.Casts P f := by
  have hr : Returns (.id ℝ _) P (B i) := per_B h
  rw [show i.Casts P = (fun f => Solves (A i) (B i) f ∧ Returns (.id ℝ _) P f) from ?_]
  · exact (clear hθ h).solve (cont_B hθ h) hr
  funext f
  rw [Input.Casts, law_iff hθ h,and_comm]
  rfl

theorem dcast (hθ : θ.Valid) (h : i.Prepared P) (hi : i.Law univ)
    {z : ℝ} (hz : Real.exp (-i.margin * P) ≤ |z|)
    (hv : i.DLamp v univ) (ht : v.shift P = z • v) :
    ∃! f, i.DCasts v P z f := by
  let Z : End W := z • ContinuousLinearMap.id ℝ _
  have hr : Returns Z P (D i v) := by
    intro s
    rw [D_shift hθ h hv.reg,ht,map_smul]
    rfl
  rw [show i.DCasts v P z = (fun f => Solves (A i) (D i v) f ∧ Returns Z P f) from ?_]
  · exact ((stable hθ h).real hz).solve (cont_D hθ h hi hv) hr
  funext f
  rw [Input.DCasts, dlaw_iff hθ h hv,and_comm]
  rfl

theorem ccast (hθ : θ.Valid) (h : i.Prepared P) (hi : i.Law univ)
    {z : ℂ} (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
    {v : Cx (Input θ)} (hv : ∀ w, i.DLamp (v w) univ)
    (ht : Input.Twist P z v) :
    ∃! f, i.CCasts v P z f := by
  have hr : Cx.Twist P z (DC i v) := by
    intro w s
    change D i (v w) _ = _
    rw [D_shift hθ h (hv w).reg, ht]
    rfl
  have hc : ∀ w, Continuous (DC i v w) := fun w => cont_D hθ h hi (hv w)
  rw [show i.CCasts v P z =
    (fun f : Cx (ℝ → W) => Cx.Twist P z f ∧ ∀ w, Solves (A i) (DC i v w) (f w)) from ?_]
  · exact (stable hθ h).twist_solve hz hc hr
  funext f
  exact propext (and_congr_right (fun _ => forall_congr' fun w => dlaw_iff hθ h (hv w)))

theorem wave_source (hθ : θ.Valid) (h : i.Prepared P)
    {z : ℂ} (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
    {e : Cx (ℝ → WaveSlots θ)} (ht : Cx.Twist P z e)
    (hc : ∀ w, Continuous (e w)) :
    ∃ f : Cx (ℝ → WaveSlots θ), Cx.Twist P z f ∧
      ∀ w t, HasDerivAt (f w)
        ((i.dfield ((0 : Input θ).setWave (f w)) t).wave + e w t) t := by
  obtain ⟨f,hr,hs⟩ := ((stable hθ h).twist_solve hz hc ht).exists
  refine ⟨f,hr,fun w t => ?_⟩
  have hd := hs w t
  rw [← linear hθ h] at hd
  exact hd

theorem ancient (hθ : θ.Valid) (h : i.Prepared P)
    {f : ℝ → WaveSlots θ} {t : ℝ} {C}
    (hl : i.DLaw ((0 : Input θ).setWave f) (Iic t))
    (hb : ∀ s ≤ t, ‖f s‖ ≤ C * Real.exp (-i.margin * s)) :
    f t = 0 := by
  apply (stable hθ h).ancient _ _ ⟨C,hb⟩
  intro s hs
  rw [← linear hθ h]
  exact (hl _ hs).slotSnd

end

/-! ### Sliding-window operators -/

open scoped unitInterval

abbrev Path (θ : Turf) := C(I, Readout θ)

/-- Read one period of the (waveless) background, starting at t. -/
def track (P : ℝ) (i : Input θ) (t : ℝ) : Path θ := scan P (background i) t

variable {i : Input θ} {P : ℝ}

theorem per_track (h : i.Prepared P) : Function.Periodic (track P i) P :=
  scan_per (per_bg h) P

theorem cont_track (hθ : θ.Valid) (h : i.Prepared P) : Continuous (track P i) :=
  continuous_scan (cont_bg hθ h) P

theorem compact_track (hθ : θ.Valid) (h : i.Prepared P) : IsCompact (range (track P i)) := by
  rw [← (per_track h).image_Icc h.pos 0]
  exact isCompact_Icc.image (cont_track hθ h)

variable [Engine]

def both (b : Readout θ) := cx (matrix b)

def Ready (P : ℝ) (a : Path θ) : Prop :=
  (∀ u, (a u).Fine) ∧
    (gap P (nem matrix a) (.id ℝ _)).IsInvertible

def BothReady (P : ℝ) (a : Path θ) (z : ℂ) : Prop :=
  Ready P a ∧
    (gap P (nem both a) (cscalar z)).IsInvertible

/-- Base wave slot operator. -/
def read (P : ℝ) (a : Path θ) : W :=
  pick P (nem matrix a) (.id ℝ _) (nem fire a)

/-- Twisted wave slot operator from a window of the forcing term. -/
def listen (P : ℝ) (a : Path θ) (z : ℂ) : C(I,Scan W) →L[ℝ] Scan W :=
  pick P (nem both a) (cscalar z)

variable [LocatorAPI]

theorem cd_both (hθ : θ.Valid) {b : Readout θ} (hb : b.Fine) :
    ContDiffAt ℝ ∞ both b :=
  (cx (E:=W) (F:=W)).contDiff.comp_contDiffAt _ (cd_matrix hθ hb)

variable {a : Path θ} {z : ℂ}

theorem Ready.mat (ha : Ready P a) (hθ : θ.Valid) :
    ContDiffAt ℝ ∞ (nem matrix) a :=
  contDiffAt_nem (fun u => cd_matrix hθ (ha.1 u)) (by decide)

theorem Ready.both_cd (ha : Ready P a) (hθ : θ.Valid) :
    ContDiffAt ℝ ∞ (nem both) a :=
  contDiffAt_nem (fun u => cd_both hθ (ha.1 u)) (by decide)

theorem Ready.near (ha : Ready P a) (hθ : θ.Valid) :
    ∀ᶠ b in 𝓝 a, Ready P b := by
  have hg := cd_gap (contDiffAt_const (c:=P)) (ha.mat hθ)
    (contDiffAt_const (c := .id ℝ W))
  exact (eventually_all_path₀ (p := Lens.Fine)
    (fun u => Lens.viewL.continuous.continuousAt.eventually ((ha.1 u).eventually))).and
    (hg.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds ha.2))

theorem cd_read (hθ : θ.Valid) (ha : Ready P a) :
    ContDiffAt ℝ ∞ (read P) a := by
  have h := cd_pick (contDiffAt_const (c:=P)) (ha.mat hθ)
    (contDiffAt_const (c := .id ℝ W)) ha.2
  have hc := h.clm_apply (contDiffAt_nem (fun u => cd_fire hθ (ha.1 u)) (by decide))
  exact hc

attribute [local irreducible] gap pick

theorem BothReady.near (ha : BothReady P a z) (hθ : θ.Valid) :
    ∀ᶠ x in 𝓝 (a,z), BothReady P x.1 x.2 := by
  have hg := cd_gap (contDiffAt_const (c:=P)) ((ha.1.both_cd hθ).slotComp (p:=(a,z)) contDiffAt_fst rfl)
    ((cscalar (E:=W)).contDiff.contDiffAt.slotComp contDiffAt_snd rfl)
  exact (continuous_fst.continuousAt.eventually (ha.1.near hθ)).and
    (hg.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds ha.2))

theorem cd_listen (hθ : θ.Valid) (ha : BothReady P a z) :
    ContDiffAt ℝ ∞ (Function.uncurry (listen P)) (a,z) := by
  have h := cd_pick (contDiffAt_const (c:=P)) ((ha.1.both_cd hθ).slotComp (p:=(a,z)) contDiffAt_fst rfl)
    ((cscalar (E:=W)).contDiff.contDiffAt.slotComp contDiffAt_snd rfl) ha.2
  exact h

theorem matrix_track (hθ : θ.Valid) (h : i.Prepared P) (t) :
    nem matrix (track P i t) = scan P (A i) t :=
  (scan_map (cont_bg hθ h) (fun t => (cd_matrix hθ (fine_bg h t)).continuousAt) P t).symm

theorem both_track (hθ : θ.Valid) (h : i.Prepared P) (t) :
    nem both (track P i t) = scan P (fun t => cx (A i t)) t :=
  (scan_map (cont_bg hθ h) (fun t => (cd_both hθ (fine_bg h t)).continuousAt) P t).symm

variable [Lattice]

theorem ready_track (hθ : θ.Valid) (h : i.Prepared P) (t) :
    Ready P (track P i t) := by
  refine ⟨fun u => ?_,?_⟩
  · rw [track,scan_eq (cont_bg hθ h)]
    exact fine_bg h _
  · rw [matrix_track hθ h]
    exact (clear hθ h).inv _

theorem both_ready (hθ : θ.Valid) (h : i.Prepared P) (hz : Real.exp (-i.margin * P) ≤ ‖z‖)
    (t) : BothReady P (track P i t) z := by
  refine ⟨ready_track hθ h _,?_⟩
  rw [both_track hθ h]
  exact ((stable hθ h).twisted hz).inv _

theorem read_cast (hθ : θ.Valid) (h : i.Prepared P) {f} (hf : i.Casts P f) (t) :
    f t = read P (track P i t) := by
  have e : nem fire (track P i t) = scan P (B i) t :=
    (scan_map (cont_bg hθ h) (fun t => (cd_fire hθ (fine_bg h t)).continuousAt) P t).symm
  rw [read,matrix_track hθ h,e]
  exact picked (cont_A hθ h) (cont_B hθ h)
    ((law_iff hθ h).mp hf.2) hf.1 ((clear hθ h).inv _)

theorem read_wave (hθ : θ.Valid) (h : i.Prepared P) (hl : i.Law univ) (t) :
    i.wave t = read P (track P i t) :=
  read_cast hθ h ⟨fun s => congrArg wave (h.periodic.q s),hl⟩ t

theorem read_castWave (hθ : θ.Valid) (h : i.Prepared P) (t) :
    i.castWave P t = read P (track P i t) :=
  read_cast hθ h (Classical.epsilon_spec (cast hθ h).exists) t

omit [Lattice] in
theorem dlamp (hθ : θ.Valid) (h : i.Prepared P) (hl : i.Law univ)
    {v : Input θ} (hv : v.Class (buffer θ) univ) (hd : i.DLaw v univ) :
    i.DLamp v univ := by
  have hr := Pencil.room6 hθ
  have q := regular (k:=0) hθ h.toFine (h.reg.of_le (by omega)) hl
  rw [interior_univ] at q
  have r := dregular (k:=1) hθ h.toFine (h.reg.of_le (by omega)) q (hv.of_le (by omega)) hd
  rw [interior_univ] at r
  exact ⟨hv,r.fclass,hd.dframed h.toBase hv hθ⟩

def waveC (v : Cx (Input θ)) : Cx (ℝ → W) :=
  Cx.map ({
    toFun := Input.wave, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl } : Input θ →ₗ[ℝ] (ℝ → W)) v

/-- Forcing map into a real pair. -/
def force (i : Input θ) (v : Cx (Input θ)) :=
  recordAt (DC i v)

omit [LocatorAPI] [Lattice] in
theorem force_pair (i : Input θ) (v : Cx (Input θ)) (t) :
    force i v t = pairL (D i (v 1) t, D i (v (-Complex.I)) t) :=
  (pairL_self _).symm

theorem listen_wave (hθ : θ.Valid) (h : i.Prepared P) (hl : i.Law univ)
    {v : Cx (Input θ)} (ht : Input.Twist P z v)
    (hv : ∀ w, (v w).Class (buffer θ) univ ∧ i.DLaw (v w) univ)
    {t} (ha : BothReady P (track P i t) z) (w) :
    (v w).wave t = probeL w (listen P (track P i t) z (scan P (force i v) t)) := by
  let y := waveC v
  let a t := cx (A i t)
  have hc : Continuous a := cx.continuous.comp (cont_A hθ h)
  have hb : Continuous (force i v) :=
    cont_scan (fun w => cont_D hθ h hl (dlamp hθ h hl (hv w).1 (hv w).2))
  have hs : Solves a (force i v) (recordAt y) :=
    solves_record.mpr fun w => solves_of_dlaw hθ h (hv w).2
  have hr : Returns (cscalar z) P (recordAt y) :=
    returns_record.mpr fun w s => congrArg (fun j : Input θ => j.wave s) (ht w)
  have hg := ha.2
  rw [both_track hθ h] at hg
  rw [listen,both_track hθ h]
  have e := congrArg (probeL w) (picked hc hb hs hr hg)
  exact e

theorem cd_cast {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hθ : θ.Valid)
    {i : E → Input θ} {x} (h : ∀ᶠ y in 𝓝 x, (i y).Prepared P)
    {k : ℕ} (hc : ∀ t, ContDiffAt ℝ k
      (fun z : E × ℝ => (i z.1).lens (depth θ) z.2) (x,t))
    (t) :
    ContDiffAt ℝ k (fun z : E × ℝ => (i z.1).castWave P z.2) (x,t) := by
  have cb s : ContDiffAt ℝ k (Function.uncurry (fun y => background (i y))) (x,s) :=
    wipe.contDiff.comp_contDiffAt _ (hc s)
  have ct : ContDiffAt ℝ k (fun z : E × ℝ => track P (i z.1) z.2) (x,t) :=
    cd_scan cb (by simp) P t
  have cm := ((cd_read hθ (ready_track hθ h.self_of_nhds t)).of_le nat_infty).slotComp ct rfl
  refine cm.congr_of_eventuallyEq ?_
  filter_upwards [((continuous_fst (Y := ℝ)).continuousAt (x := (x,t))).eventually h]
    with z hz using read_castWave hθ hz _

end Casting

theorem casting [Engine] [LocatorAPI] [Lattice] : CastAPI where
  cast hθ _ _ h := Casting.cast hθ h
  dcast hθ _ _ _ h hi _ hz hv ht := Casting.dcast hθ h hi hz hv ht
  ccast hθ _ _ h hi _ hz _ hv ht := Casting.ccast hθ h hi hz hv ht
  wave_source hθ _ _ h _ _ hz _ ht hc := Casting.wave_source hθ h hz ht hc
  ancient hθ _ _ h _ _ _ _ hl hb := Casting.ancient hθ h hl hb
  cd_cast hθ _ _ _ _ _ _ h _ hc t := Casting.cd_cast hθ h hc t

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.SlotDesk.casting

/-!
## Transfer of all jets

Take windows on sliding unit intervals, including for nonstandard
starting times. Compactness for base window data comes just from
first derivative bounds, so a *fixed* width around the reference
suffices: no need to bound arbitrarily high derivatives of our
Banach-space operators on a sequence of shrinking neighborhoods.
-/

namespace Transfer
open SmoothBranching.Extensions

open Band _root_.Filter _root_.Set SmoothBranching.Ultra
open scoped unitInterval

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jnorm_path {f : X → C(I,E)} {x : X} {k : ℕ} {r : ℝ}
    (hc : ContDiffAt ℝ k f x) (hr : 0 ≤ r)
    (h : ∀ u, jnorm k (fun y => f y u) x ≤ r) :
    jnorm k f x ≤ r := by
  refine jnorm_le_iff.mpr fun i hi =>
    ContinuousMultilinearMap.opNorm_le_bound hr fun m =>
      (ContinuousMap.norm_le _ (by positivity)).mpr fun u => ?_
  let L : C(I,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ u
  have a : ‖iteratedFDeriv ℝ i (L ∘ f) x‖ ≤ r :=
    jnorm_le_iff.mp (h u) i hi
  rw [L.iteratedFDeriv_comp_left hc (by exact_mod_cast hi)] at a
  exact ContinuousMultilinearMap.le_of_opNorm_le a m

theorem jet_path {f : Hy (X → C(I,E))} {x : Hy X} {k : Hy ℕ} {r : Hy ℝ} {b : Budget}
    (hc : Ev (ContDiffAt ℝ k f x))
    (h : ∀ u : Hy I, JetAt b k r (fun y => f y u) x) :
    JetAt b k r f x := by
  obtain ⟨C,hb,hp,hC⟩ := jetAt_uniform b (fun _ => True) (fun _ => k)
    (fun _ => r) (fun u y => f y u) (fun _ => x) (fun u _ => h u)
  refine ⟨hc,C,b.bound_one.mp hb,hp,?_⟩
  filter_upwards [hC,hc,hp] with _ hC hc hp
  rw [abs_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_path hc (by positivity) (fun u => (hC u trivial).2)

variable {P : ℝ} {p : Hy X}

def Bundle (p : Hy X) (f : Hy (X → ℝ → E)) (r : Hy (ℝ → ℝ)) : Prop :=
  ∀ t : Hy ℝ, AllJetAt .base (r t) (Function.uncurry f) (p,t)

theorem Bundle.scan {f : Hy (X → ℝ → E)} {r : Hy (ℝ → ℝ)}
    (h : Bundle p f r)
    (hc : Ev (∀ᶠ x in 𝓝 p, Continuous (f x)))
    (hP : 0 < P) (hr : ∀ t u : Hy ℝ, Ev (u ∈ Icc 0 P) → r (t+u) ≲ r t) :
    Bundle p (fun x => scan P (f x)) r := by
  intro t k
  apply jet_path
  · have hd : Ev (∀ s, ContDiffAt ℝ k (Function.uncurry f) (p,s)) :=
      ev_forall.mpr fun s => (h s k).cd
    filter_upwards [hd] with _ hd using cd_scan hd (by simp) P t
  · intro u
    let s : Hy ℝ := (u:ℝ)*P
    have hh := (h (t+s) k).mono (Budget.bound_base.mpr (hr t s (.of_forall (
      ⟨mul_nonneg u.2.1 hP.le, mul_le_of_le_one_left hP.le u.2.2⟩))))
    have e : Ev ((p,t+s) = ((0 : X),s)+(p,t)) := .of_forall (
      Prod.ext (zero_add p).symm (add_comm t s))
    have hh' := JetAt.comp_add_left (x := (p,t)) ((0:X),s) (hh.congr_point e)
    apply hh'.congr
    filter_upwards [hc] with _ hc
    filter_upwards [(continuous_fst.continuousAt (x := (p,t))).eventually hc] with y hy
    change Band.scan P (f y.1) y.2 u = f (0+y.1) (s+y.2)
    rw [zero_add, add_comm s, scan_eq hy]

theorem Bundle.lipschitz {f : Hy (X → ℝ → E)} (h : Bundle p f 1) :
    ∃ C : ℝ, 0 ≤ C ∧ Ev (∀ t s, dist (f p t) (f p s) ≤ C * dist t s) := by
  obtain ⟨D,hb,-,hd⟩ := jetAt_uniform Budget.base (fun _ => True) (fun _ => 1) (fun _ => 1)
    (fun _ => Function.uncurry f) (fun t => (p,t)) (fun t _ => h t 1)
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hb)
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [hd,hC] with _ hd hC
  let g := Function.uncurry f
  let S := ({p} : Set X) ×ˢ (univ : Set ℝ)
  have h₁ x (hx : x ∈ S) : ContDiffAt ℝ 1 g x ∧ jnorm 1 g x ≤ D := by
    rcases x with ⟨x,t⟩
    change x = p ∧ _ at hx
    rcases hx with ⟨rfl,_⟩
    simpa using hd t trivial
  intro t s
  have hs : Convex ℝ S := (convex_singleton p).prod convex_univ
  have hd' := hs.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h₁ x hx).1.differentiableAt_one)
    (fun x hx => show ‖fderiv ℝ g x‖ ≤ |C| by
      rw [← norm_iteratedFDeriv_one]
      exact (jnorm_le_iff.mp (h₁ x hx).2 _ le_rfl).trans
        ((le_abs_self _).trans (hC.trans (le_abs_self _))))
    (show (p,s) ∈ S from ⟨rfl,trivial⟩)
    (show (p,t) ∈ S from ⟨rfl,trivial⟩)
  simpa [g, dist_eq_norm, Prod.norm_def] using hd'

theorem near_of_val [FiniteDimensional ℝ E] {x : Hy E}
    (h : ‖x‖ ≲[Budget.base] 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp h)
  apply exists_near_of_norm_le (C:=C)
  filter_upwards [hC] with _ hC using (le_abs_self _).trans hC

theorem Bundle.near_scan [FiniteDimensional ℝ E] {f : Hy (X → ℝ → E)} (h : Bundle p f 1)
    (hc : Ev (Continuous (f p))) (P : ℝ) (t : Hy ℝ) :
    ∃ a, Near (𝓝 a) (Band.scan P (f p) t) := by
  obtain ⟨C,hC,hb⟩ := h.lipschitz
  choose g hg using (fun u : I => near_of_val (h (t + (u:ℝ)*P)).val)
  let q : Hy C(I,E) := Band.scan P (f p) t
  have hn (u : I) : Near (𝓝 (g u)) (q u) := by
    apply (hg u).congr
    filter_upwards [hc] with _ hc using (scan_eq hc _ _ _).symm
  let D := C*|P|
  have hd : Ev (∀ u v : I, dist (q u) (q v) ≤ D * dist u v) := by
    filter_upwards [hb,hc] with _ hb hc
    intro u v
    simp only [q,scan_eq hc]
    refine (hb _ _).trans ?_
    rw [dist_add_left, Real.dist_eq, ← sub_mul, abs_mul, mul_comm _ |P|, ← mul_assoc]
    exact le_rfl
  have lip : LipschitzWith ⟨D,mul_nonneg hC (abs_nonneg _)⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    exact ((hn u).dist (hn v)).le (Near.const _) (by
      filter_upwards [hd] with _ hd using hd u v)
  refine ⟨⟨g, lip.continuous⟩, ContinuousMap.tendsto_iff_eval.mpr fun u => ?_⟩
  apply (tendsto_prod_near (fun u => q u) _).mpr
  intro v hv
  apply (hn u).trans_dist
  have tend := (Near.const D).mul ((Near.const u).dist hv)
  rw [dist_self, mul_zero] at tend
  exact squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (by filter_upwards [hd] with _ hd using hd u v) tend

end Transfer

theorem low_dlens {m : ℕ} (h : m ≤ n) (i v : Input θ) (t) :
    Lens.lowL h (i.dlens v n t) = i.dlens v m t := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change Jar.low h (jar _ v.g _ + Jar.step _ _) = jar _ v.g _ + Jar.step _ _
  rw [map_add,Jar.low_jar,Jar.step,Jar.step,map_sum]
  simp only [map_smul]
  rfl

theorem norm_low {m : ℕ} (h : m ≤ n) (a : Lens θ n) :
    ‖Lens.lowL h a‖ ≤ ‖a‖ := by
  refine max_le_max le_rfl (max_le_max le_rfl ?_)
  change ‖Jar.low h a.g‖ ≤ ‖a.g‖
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun _ => norm_le_pi_norm a.g _)

theorem depth_le : depth θ ≤ focus θ := by unfold depth focus; omega

namespace Transfer

open Casting Filter Set SmoothBranching.Ultra Band

variable [Engine]

structure Ticket (δ P : ℝ) (i : Input θ) (z₀ : ℂ) : Prop where
  valid : θ.Valid
  ref : i.Prepared P
  pos : 0 < δ
  safe (t : ℝ) {a : Casting.Path θ} {z : ℂ} :
    dist a (track P i t) ≤ δ → dist z z₀ ≤ δ → BothReady P a z

variable {P δ : ℝ} {i : Input θ} {z₀ : ℂ}

theorem ticket [LocatorAPI] [Lattice] (hθ : θ.Valid) (hi : i.Prepared P)
    (hz : Real.exp (-i.margin * P) ≤ ‖z₀‖) :
    ∃ δ, Ticket δ P i z₀ := by
  have ho : IsOpen {x : Casting.Path θ × ℂ | BothReady P x.1 x.2} :=
    isOpen_iff_mem_nhds.mpr fun _ h => BothReady.near h hθ
  obtain ⟨δ,hδ,h⟩ := ((compact_track hθ hi).prod (isCompact_singleton (x:=z₀)))
    |>.exists_cthickening_subset_open ho (by
      rintro ⟨a,z⟩ ⟨⟨t,(e : _ = a)⟩,(g : z = z₀)⟩
      subst a z
      exact both_ready hθ hi hz t)
  refine ⟨δ,hθ,hi,hδ,?_⟩
  intro t a z ha hz
  exact h (Metric.mem_cthickening_of_dist_le (a,z) (track P i t,z₀) δ _
    ⟨mem_range_self _,rfl⟩ (max_le ha hz))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : Hy X} {j : Hy (X → Input θ)}

theorem bg_bundle (h : Twist.Path P δ i p j) :
    Bundle p (fun x => background (j x)) 1 := by
  intro t
  exact (h.jet t).map (Lens.lowL depth_le)

namespace Ticket
open SmoothBranching.Ultra.Extensions

variable (r : Ticket δ P i z₀) (h : Twist.Path P δ i p j)
include r h

theorem bg_cont : Ev (∀ᶠ x in 𝓝 p, Continuous (background (j x))) := by
  filter_upwards [h.base] with _ hb
  exact hb.mono fun _ hx => cont_bg r.valid hx.1

theorem track_bundle :
    Bundle p (fun x => track P (j x)) 1 :=
  (bg_bundle h).scan (r.bg_cont h) r.ref.pos (fun _ _ _ => .rfl)

theorem base_limit (t : Hy ℝ) (z : ℂ) (hz : dist z z₀ ≤ δ) :
    ∃ a : Casting.Path θ, Near (𝓝 a) (track P (j p) t) ∧ BothReady P a z := by
  have hc : Ev (Continuous (background (j p))) :=
    (r.bg_cont h).mono fun hx => hx.self_of_nhds
  obtain ⟨a,ha⟩ := (bg_bundle h).near_scan hc P t
  obtain ⟨_,⟨t₀,rfl⟩,h₀⟩ := (compact_track r.valid r.ref).exists_near
    (x := track P i t) (.of_forall (mem_range_self _))
  refine ⟨a,ha,r.safe t₀ ((ha.dist h₀).le (Near.const _) ?_) hz⟩
  filter_upwards [h.near,hc] with _ he hc
  apply (ContinuousMap.dist_le r.pos.le).mpr
  intro u
  rw [track,scan_eq hc,scan_eq (cont_bg r.valid r.ref)]
  have g s : dist (background (j p) s) (background i s) ≤ δ := by
    have e := norm_low depth_le (Twist.blank (j p) s - Twist.blank i s)
    rw [map_sub] at e
    rw [dist_eq_norm]
    exact e.trans (by rw [← dist_eq_norm]; exact (he s).le)
  exact g _

theorem ready_limit (t : Hy ℝ) :
    ∃ a : Casting.Path θ, Near (𝓝 a) (track P (j p) t) ∧ Ready P a := by
  obtain ⟨a,ha,hb⟩ := r.base_limit h t z₀ (by simpa using r.pos.le)
  exact ⟨a,ha,hb.1⟩

theorem bg_limit (t : Hy ℝ) :
    ∃ a : Readout θ, Near (𝓝 a) (background (j p) t) ∧ a.Fine := by
  obtain ⟨a,ha,hb⟩ := r.ready_limit h t
  refine ⟨a 0,(ha.map_nhds (ContinuousMap.evalCLM ℝ 0).continuous.continuousAt).congr ?_,hb.1 0⟩
  filter_upwards [r.bg_cont h] with _ hc
  change Band.scan _ _ _ _ = _
  rw [scan_eq hc.self_of_nhds]
  simp

variable [LocatorAPI] [Lattice]

theorem wave_bundle : Bundle p (fun x => (j x).wave) 1 := by
  intro t
  obtain ⟨a,ha,hb⟩ := r.ready_limit h t
  have hg := AllJetAt.of_near (b := Budget.base) (Casting.cd_read r.valid hb) ha
  have hh := (r.track_bundle h t).comp_left hg
  apply hh.congr
  filter_upwards [h.base] with _ hc
  exact ((continuous_fst.continuousAt (x := (p,t))).eventually hc).mono
    fun y hy => read_wave r.valid hy.1 hy.2 y.2

theorem lens_bundle : Bundle p (fun x => (j x).lens (depth θ)) 1 := by
  intro t
  exact ((bg_bundle h t).prodMk (r.wave_bundle h t)).map writeL

theorem torch_bundle :
    Bundle p (fun x t => torch ((j x).lens (depth θ) t)) 1 := by
  intro t
  obtain ⟨a,ha,hf⟩ := r.bg_limit h t
  obtain ⟨w,hw⟩ := near_of_val (r.wave_bundle h t).val
  have hn : Near (𝓝 (write a w)) ((j p).lens (depth θ) t) :=
    (ha.prodMk hw).map_nhds writeL.continuous.continuousAt
  exact (r.lens_bundle h t).comp_left
    (AllJetAt.of_near (cd_torch r.valid (fine_write hf w)) hn)

variable {z : Hy ℂ} {v : Hy (X → Cx (Input θ))} {R : Hy (ℝ → ℝ)}
variable (hv : Twist.DPath P δ z₀ p j z v R)
include hv

theorem D_bundle (w : ℂ) (hw : w ∈ Twist.probes) :
    Bundle p (fun x => D (j x) (v x w)) R := by
  intro t
  have a := r.torch_bundle h t
  have b := (hv.jet t w hw).map (Lens.lowL depth_le)
  have c := a.clm_apply b
  simp only [Pi.one_apply,one_mul] at c
  apply c.congr
  filter_upwards [hv.var] with _ he
  filter_upwards [(continuous_fst.continuousAt (x := (p,t))).eventually he] with y hy
  change D _ _ _ = torch _ (Lens.lowL _ (Input.dlens _ _ _ _))
  rw [D_eq r.valid (hy.2 w).1, low_dlens]

theorem force_bundle :
    Bundle p (fun x => force (j x) (v x)) R := by
  intro t
  have a := r.D_bundle h hv 1 (by simp [Twist.probes]) t
  have b := r.D_bundle h hv (-Complex.I) (by simp [Twist.probes]) t
  have c := (a.prodMk b).map pairL
  exact c.congr (.of_forall (.of_forall fun _ => force_pair ..))

theorem band_bundle :
    Bundle p (fun x => scan P (force (j x) (v x))) R := by
  apply (r.force_bundle h hv).scan _ r.ref.pos hv.fare
  filter_upwards [h.base,hv.var] with _ ha hb
  filter_upwards [ha,hb] with x ha hb
  exact cont_scan fun w => cont_D r.valid ha.1 ha.2 (dlamp r.valid ha.1 ha.2
    (hb.2 w).1 (hb.2 w).2)

theorem variation (w : ℂ) : Bundle p (fun x => (v x w).wave) R := by
  obtain ⟨c,hc,hn⟩ := (isCompact_closedBall z₀ δ).exists_near
    (x:=z) (hv.near.mono fun h => h.le)
  have hz : ‖z‖ ≲[Budget.base] 1 := by
    obtain ⟨D,_,hb⟩ := hn.bounded
    exact Budget.bound_base.mpr (bound_one_iff.mpr ⟨D, hb.mono fun h => by simpa using h.le⟩)
  intro t
  obtain ⟨a,ha,hr⟩ := r.base_limit h t c hc
  have hb := AllJetAt.of_near (b := Budget.base) (cd_listen r.valid hr) (ha.prodMk hn)
  have hj := (r.track_bundle h t).prodMk (AllJetAt.const hz)
  have he := hj.comp_left hb
  have g := (he.clm_apply (r.band_bundle h hv t)).map (probeL w)
  simp only [one_mul] at g
  apply g.congr
  have hoy : Ev (BothReady P (track P (j p) t) z) :=
    (ha.prodMk hn).mem (hr.near r.valid)
  filter_upwards [h.base,hv.var,(hj 0).cd,hoy] with _ hc hd he ho
  filter_upwards [(continuous_fst.continuousAt (x := (p,t))).eventually (hc.and hd),
    he.continuousAt.eventually (ho.near r.valid)] with y h hy
  exact listen_wave r.valid h.1.1 h.1.2 h.2.1 h.2.2 hy w

end Ticket

theorem theorem_transfer [LocatorAPI] [Lattice] (hθ : θ.Valid) (hi : i.Prepared P)
    (hz : Real.exp (-i.margin * P) ≤ ‖z₀‖) :
    ∃ δ > 0, Twist.Transfer P δ i z₀ := by
  obtain ⟨δ,r⟩ := ticket hθ hi hz
  exact ⟨δ,r.pos,⟨fun h => r.wave_bundle h,fun h hv t w _ => r.variation h hv w t⟩⟩

end Transfer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.SlotDesk

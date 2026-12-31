module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspAlign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Algebra
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Tape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Turn
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Reading a central packet

Physical word of the central packet, as an operator from TT messages
to displacements in the aligned spatial coordinates. Physical here
means at the scale of a slice, not transported to that of a tape page.

Also read its Eulerian variation (microlocal part). The commutation
with a chart variation is kept explicitly. The cutoff is not part of
the packet word, so it and its variation will always go outside.

See Hc4 and V.F2. Ordinary degree bounds are useful alongside support
bounds in gain.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section
namespace Cusp
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}
open scoped SmoothBranching.Weyl.Fast

abbrev Word := WOp SymIx (Fin 2)

/-- Guard on the slots we read. -/
def Used (θ : Turf) (k : ℕ) (m : Mono) :=
  Allowed θ k m ∧ ∀ r : Rates, r.Valid θ.a → 0.47 * θ.α * k ≤ m.gain r.weight

/-- Uniform gain and depth bounds on the center's correction. -/
def Gain (θ : Turf) (m : Mono) :=
  ∀ r : Rates, r.Valid θ.a →
    0.47 * θ.α ≤ m.gain r.weight ∧ 0.01 * θ.α ^ 2 * m.depth ≤ m.gain r.weight

def width (θ : Turf) := N θ * (N θ + 20)

namespace WaveSlots

def block (q : WaveSlots θ) (k : Fin (N θ)) : Word :=
  ∑ m : allowed θ (k.val + 1), WOp.single m (Matrix.of (q.2 ⟨k, m⟩))

def correction (q : WaveSlots θ) (k : Fin (N θ)) : Word :=
  WOp.cut (Used θ (k.val + 1)) (q.block k)

def amend (q : WaveSlots θ) : Word := ∑ k, q.correction k

end WaveSlots

namespace View

def row (w : View θ) : ℕ → Word
  | 0 => WOp.C w.J
  | k + 1 => if h : k < N θ then w.q.wave.correction ⟨k, h⟩ else 0

def center (w : View θ) : Word :=
  WOp.C w.J + w.q.wave.amend

def δcenter (w v : View θ) : Word :=
  WOp.C (fderiv ℝ J w v) + v.q.wave.amend

end View

/-! The spatial part of a frame variation as a vector field. -/

section
variable {a : ℕ}

def opMode : Mode a → Mono
  | .ang s => Mono.poly (Fin.cons 0 s.val.count) + Mono.D 0
  | .scale => Mono.X 0 + Mono.D 0
  | .move i => Mono.D i.succ
  | .mat i j => Mono.X j.succ + Mono.D i.succ
  | .spin => 0

def opWeight : Mode a → ℝ
  | .ang s => (Taylor.fact s.val : ℝ)⁻¹
  | .spin => 0
  | _ => 1

def opSlot (n : Type) [DecidableEq n] (s : Slot a) : WOp n n :=
  ∑ i, (s i * opWeight i) • WOp.letter n (opMode i)

end

def View.pre (w v : View θ) := w.frame.pre v.frame

/-- Eulerian variation at fixed physical message function. -/
def View.dcenter (w v : View θ) : Word :=
  w.δcenter v - opSlot SymIx (w.pre v) * w.center

namespace Input
open SmoothBranching.Cusp.Input

def pre (i v : Input θ) (t : ℝ) := (i.frame t).pre (v.frame t)

def center (i : Input θ) (t : ℝ) : Word := (i.view t).center

def dcenter (i v : Input θ) (t : ℝ) : Word :=
  (i.view t).dcenter (i.dview v t)

theorem dcenter_eq (i v : Input θ) (t : ℝ) :
    i.dcenter v t =
      (WOp.C (i.dJ v t) + (v.wave t).amend) -
      opSlot SymIx (i.pre v t) * i.center t := rfl

end Input

/-! ## Corrections -/

theorem Used.gain {k : ℕ} {m : Mono} (hu : Used θ k m) (hk : 1 ≤ k) : Gain θ m := by
  intro r hr
  refine ⟨?_, (hu.1.2 r hr).2⟩
  exact le_trans (le_mul_of_one_le_right (by unfold Turf.α; positivity) (by exact_mod_cast hk))
    (hu.2 r hr)

theorem Used.zero (θ) : Used θ 0 0 := by simp [Used, Allowed]

namespace WaveSlots

variable (k : Fin (N θ)) (q : WaveSlots θ)

def blockL : WaveSlots θ →L[ℝ] Word := LinearMap.toContinuousLinearMap {
  toFun := fun q => q.block k
  map_add' p q := by
    simp only [block, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => map_add (WOp.singleₗ m) _ _)
  map_smul' c p := by
    simp only [block, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun m _ => map_smul (WOp.singleₗ m) c _) }

def correctionL : WaveSlots θ →L[ℝ] Word :=
  (WOp.cutL (Used θ (k.val + 1))).comp (blockL k)

def amendL : WaveSlots θ →L[ℝ] Word := ∑ j, correctionL j

theorem correctionL_apply : correctionL k q = q.correction k := rfl

theorem amendL_apply : amendL q = q.amend := by simp [amendL, amend, correctionL_apply]

theorem coeff_block (m : allowed θ (k.val + 1)) :
    (q.block k).coeff m = Matrix.of (q.2 ⟨k, m⟩) := by simp [block]

theorem on_block : (q.block k).On (Allowed θ (k.val + 1)) :=
  WOp.on_sum fun m _ => WOp.on_single ((mem_allowed ..).mp m.property)

theorem coeff_correction (m : allowed θ (k.val + 1)) (hu : Used θ (k.val + 1) m) :
    (q.correction k).coeff m = Matrix.of (q.2 ⟨k, m⟩) := by
  classical
  rw [correction, WOp.coeff_cut, ite_eq_left hu, coeff_block]

theorem used_correction : (q.correction k).On (Used θ (k.val + 1)) := WOp.on_cut _ _

theorem gain_amend : q.amend.On (Gain θ) :=
  WOp.on_sum fun j _ => (used_correction j q).mono fun _ h => h.gain (by omega)

theorem depth_amend : q.amend.depth ≤ width θ :=
  WOp.depth_le.mpr (WOp.on_sum fun j _ =>
    (used_correction j q).mono fun _ h => h.1.1.trans (Nat.mul_le_mul_right _ j.isLt))

end WaveSlots

section

variable {a : ℕ}

lemma depth_opMode (i : Mode a) : (opMode i).depth ≤ a + 2 := by
  cases i with
  | ang s =>
    let u := Fin.cons (α := fun _ => ℕ) 0 s.val.count
    have hu : (Mono.poly u).depth ≤ a := by
      simpa [Mono.depth, u, Fin.sum_univ_succ, Taylor.sum_count] using Taylor.mem_through.mp s.property
    exact (Mono.depth_add_le (Mono.poly u) _).trans (by rw [Mono.depth_D]; omega)
  | mat i j =>
    unfold opMode
    refine (Mono.depth_add_le _ _).trans ?_
    simp
  | scale =>
    unfold opMode
    refine (Mono.depth_add_le _ _).trans ?_
    simp
  | _ => simp [opMode]

variable (n : Type) [Fintype n] [DecidableEq n]

def opSlotL : Slot a →L[ℝ] WOp n n :=
  LinearMap.toContinuousLinearMap {
    toFun := opSlot n
    map_add' _ _ := by simp [opSlot, add_mul, add_smul, Finset.sum_add_distrib]
    map_smul' _ _ := by simp [opSlot, mul_assoc, mul_smul, Finset.smul_sum] }

omit [Fintype n] in
lemma depth_opSlot (s : Slot a) : (opSlot n s).depth ≤ a + 2 :=
  WOp.depth_le.mpr (WOp.on_sum fun i _ => (WOp.on_letter (depth_opMode i)).smul _)

end

namespace View

variable (w v : View θ)

theorem depth_center : w.center.depth ≤ width θ :=
  WOp.depth_add_le (by simp) (WaveSlots.depth_amend _)

theorem depth_δcenter : (w.δcenter v).depth ≤ width θ :=
  WOp.depth_add_le (by simp) (WaveSlots.depth_amend _)

theorem depth_dcenter : (w.dcenter v).depth ≤ width θ + θ.a + 2 := by
  unfold dcenter
  refine WOp.depth_sub_le ((w.depth_δcenter v).trans (by omega)) ((WOp.depth_mul_le ..).trans ?_)
  simpa only [← Nat.add_assoc, Nat.add_comm] using Nat.add_le_add
    (depth_opSlot SymIx (w.pre v)) w.depth_center

theorem gain_center : (w.center - WOp.C w.J).On (Gain θ) := by
  simpa [center] using WaveSlots.gain_amend w.q.wave

theorem used_row (k) : (w.row k).On (Used θ k) := by
  cases k with
  | zero => exact WOp.on_single (Used.zero θ)
  | succ k =>
    rw [row]
    split
    · rename_i h; exact WaveSlots.used_correction (θ:=θ) ⟨k, h⟩ w.q.wave
    · exact WOp.on_zero

theorem sum_row : ∑ k ∈ Finset.range (N θ+1), w.row k = w.center := by
  rw [Finset.sum_range_succ', ← Fin.sum_univ_eq_sum_range, add_comm]
  simp [row, center, WaveSlots.amend]

open ContinuousLinearMap

def amendL : View θ →L[ℝ] Word :=
  WaveSlots.amendL.comp ((snd ℝ _ _).comp ((fst ℝ _ _).comp (snd ℝ _ _)))

theorem amendL_apply : amendL w = w.q.wave.amend := WaveSlots.amendL_apply _

private def CL : Mat 10 2 →L[ℝ] Word := WOp.singleL 0

variable {w v}

theorem cd_center (h : ContDiffAt ℝ ∞ J w) : ContDiffAt ℝ ∞ center w := by
  unfold center
  simp_rw [← amendL_apply]
  exact (CL.contDiff.contDiffAt.comp w h).add amendL.contDiff.contDiffAt

theorem fd_center (h : DifferentiableAt ℝ J w) : fderiv ℝ center w v = w.δcenter v := by
  unfold center δcenter
  simp_rw [← amendL_apply]
  have d := (CL.hasFDerivAt.comp w h.hasFDerivAt).add amendL.hasFDerivAt
  exact congrArg (· v) d.fderiv

theorem cd_δcenter (h : ContDiffAt ℝ ∞ J w) :
    ContDiffAt ℝ ∞ (Function.uncurry δcenter) (w, v) := by
  unfold Function.uncurry δcenter
  simp_rw [← amendL_apply]
  have d := h.fderiv_right (show (∞ + 1 : ℕ∞ω) ≤ ∞ from le_rfl)
  exact (CL.contDiff.comp_contDiffAt (w, v)
    ((d.comp _ contDiffAt_fst).clm_apply contDiffAt_snd)).add
      (amendL.contDiff.comp_contDiffAt _ contDiffAt_snd)

theorem cd_dcenter (ha : 1 ≤ θ.a) (hw : w.frame.OK) (h : ContDiffAt ℝ ∞ J w) :
    ContDiffAt ℝ ∞ (Function.uncurry dcenter) (w, v) :=
  (cd_δcenter h).sub (WOp.contDiffAt_mul
    ((opSlotL SymIx).contDiff.comp_contDiffAt _
      (Slot.cd_pre ha contDiffAt_fst.snd.fst.fst contDiffAt_snd.snd.fst.fst hw))
    ((cd_center h).comp (w, v) contDiffAt_fst)
    (.of_forall fun _ => depth_opSlot SymIx _)
    (.of_forall fun _ => depth_center _))

theorem lin_dcenter (ha : 1 ≤ θ.a) (hw : w.frame.OK) : IsLinearMap ℝ w.dcenter := by
  let L := hw.lin_pre ha
  have hm : IsLinearMap ℝ (fun v => opSlot SymIx (w.pre v)) := by
    let P : View θ →L[ℝ] Slot θ.a := (fst ℝ _ _).comp ((fst ℝ _ _).comp (snd ℝ _ _))
    exact ((opSlotL SymIx).toLinearMap.comp ((L.mk' _).comp P.toLinearMap)).isLinear
  unfold dcenter δcenter
  simp_rw [← amendL_apply]
  exact (((WOp.C.comp (fderiv ℝ J w).toLinearMap) + amendL.toLinearMap) -
    ((WOp.mulₗ.flip w.center).comp (hm.mk' _))).isLinear

end View

namespace Input
open SmoothBranching.Cusp.Input

variable (i : Input θ) (t : ℝ)

lemma lin_pt : IsLinearMap ℝ (fun s : Slot θ.a => s.pt 0) where
  map_add x y := by simp [Slot.pt, ← tx_add, (Slot.lin_X _).map_add]
  map_smul c x := by simp [Slot.pt, ← tx_smul, (Slot.lin_X _).map_smul]

lemma lin_dview : IsLinearMap ℝ (fun v => i.dview v t) where
  map_add x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    let z := i.tip t
    let L := fderiv ℝ i.u.uncurry z
    change x.u.uncurry z + y.u.uncurry z + L ((x.frame t + y.frame t : Slot θ.a).pt 0) = _
    rw [lin_pt.map_add, map_add, add_add_add_comm]
    rfl
  map_smul c x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    let z := i.tip t
    let L := fderiv ℝ i.u.uncurry z
    change c • x.u.uncurry z + L ((c • x.frame t : Slot θ.a).pt 0) = _
    rw [lin_pt.map_smul, map_smul, ← smul_add]
    rfl

lemma lin_dcenter (ha : 1 ≤ θ.a) (ho : (i.frame t).OK) : IsLinearMap ℝ (fun v => i.dcenter v t) :=
  (((View.lin_dcenter (w := i.view t) ha ho).mk' _).comp ((i.lin_dview t).mk' _)).isLinear

end Input

end Cusp
end

/-!
# Playback: classical formulas

Playback sums a sequence of scaled packets with an aligned cutoff.
Give the formulas for the pages (even off equations of motion);
the structure of the resulting cusp field as a function of finitely
many variables; regularity, support, and period rules. Linearity is
convenient in working with slices and equations on slabs. See Hc4,
V.F2.

There's no canonical output for a wildly growing tape. Nevertheless, by
extension one can keep the smoothness to a basic level, and some
structural properties like locality in the slot variables, regardless
of tape.
-/

section
namespace Cusp
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}
open scoped SmoothBranching.Weyl.Fast

/-- Smooth cutoff in aligned coordinates. -/
def mask (cut : ℝ) (x : V 3) :=
  ∏ i, Real.smoothTransition (2 - 2 * (x i / cut) ^ 2)

def dmask {a : ℕ} (cut : ℝ) (s : Slot a) (x : V 3) :=
  -(fderiv ℝ (mask cut) x (s.X x))

def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.Rates.vol (r : Rates) (Δ : ℝ) :=
  Real.exp (Δ * r.κ) ^ (-r.m)

variable {n : Type} [Fintype n]

/-- One value, in aligned coordinates. The word and profile are
both based at the page time; Δ is page time minus observation time. -/
def hit (r : Rates) (Δ : ℝ) (g : V 3 → ℝ)
    (W : WOp SymIx n) (f : Profile n) (y : V 3) : Ten ℝ :=
  (g y * r.vol Δ) • (W.act f (r.dil Δ * y))

def Input.packet (i : Input θ) (cut o : ℝ)
    (W : ℝ → WOp SymIx n) (f : Profile n) (z : V 4) : Ten ℝ :=
  hit i.r (o-z 0) (mask cut) (W (z 0)) f (sp (unchart i.frame z))

def Input.signal (i : Input θ) (cut o : ℝ) (d0 : ℝ → ℝ)
    (W : ℝ → WOp SymIx n) (f : Profile n) : V 4 → Ten ℝ :=
  i.packet cut o (fun t => (d0 t * Real.exp ((o-t) * i.r.κ)) •
    (WOp.letter SymIx (Mono.D 0) * W t)) f

namespace View

def spot (w : View θ) (Δ : ℝ) (g : V 3 → ℝ) (W : Word)
    (p : Page) (x : V 3) : Ten ℝ :=
  hit w.r Δ g (w.r.moveIn Δ W) (Dv θ.L p) (w.frame.inv x)

def strike (w : View θ) (cut Δ : ℝ) : Page → V 3 → Ten ℝ :=
  w.spot Δ (mask cut) w.center

/-- Strike minus its leading term, normalized, in comoving variables.
Its derivatives here include rate derivatives, since all variables are
varied together. -/
def leadError (cut : ℝ) (p : Page) (z : ℝ × V 3 × View θ) : Ten ℝ :=
  let Δ := z.1
  let y := z.2.1
  let w := z.2.2
  (w.r.vol Δ)⁻¹ • w.strike cut Δ p (w.frame.X (w.r.dil (-Δ) * y)) -
    (w.J * w.r.rot (-Δ)) *ᵥ Dv θ.L p y

def static (w : View θ) : Input θ :=
  (w.r, 0, fun _ _ => w.u, fun _ => w.q)

end View

/-- Page response written as a function of base variables and observation
point. Non-periodized. -/
def flash (θ : Turf) (cut o : ℝ) (p : Page) (z : V 4 × View θ) :=
  z.2.strike cut (o-z.1 0) p (sp z.1)

variable [Engine] in
/-- Playback value at a point, with the slots and tip field-value set to
prescribed values; spatially periodic for good values of those variables. -/
def emit (θ : Turf) (cut P : ℝ) : (ℤ → Page) →ₗ[ℝ] (V 4 × View θ → Ten ℝ) where
  toFun p z := z.2.static.play cut P p (z.1 0) (sp z.1)
  map_add' _ _ := by ext z : 1; simp
  map_smul' _ _ := by ext z : 1; simp

/-- The summation reserve (η is the natural-time growth allowed on
page sizes). -/
structure Reach (θ : Turf) (k : ℕ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  small : η ≤ 0.001
  enough : k + η * θ.S ≤ θ.S - 6

/-- Basic tape class, enough for playback formulas. -/
def Fed (θ : Turf) (P : ℝ) (p : ℤ → Page) :=
  ∃ R > 0, ∃ c, Cusp.tape θ P 0.001 R p c

/-- Regularity requirement on tape; automatic at base orders. -/
def Plays (θ : Turf) (P : ℝ) (k : ℕ) (p : ℤ → Page) :=
  Reach θ k 0.001 ∨ ∃ η, Reach θ k η ∧ ∃ R > 0, ∃ c, Cusp.tape θ P η R p c

/-- The tape has bounded longitudinal support. -/
def ShortTape (p : ℤ → Page) :=
  ∃ R > 0, ∀ j, tsupport (p j) ⊆ Page.box R

namespace Input
open SmoothBranching.Cusp.Input

/-- Field is spatially periodic and supported, in the central cube,
within the footprint. -/
structure Foot (i : Input θ) (cut : ℝ) (T : Set ℝ)
    (f : Ground (Ten ℝ)) : Prop where
  per : f.Per T
  small (t) : t ∈ T → ∀ x, ‖x‖≤0.6 → x ∉ i.footprint cut t → f t x = 0

end Input

class FlashAPI : Prop where
  cd {θ : Turf} (hθ : θ.Valid) (cut o : ℝ) (p : Page)
      (z : V 4) {w : View θ} (hw : w.Fine) :
    ContDiffAt ℝ ∞ (flash θ cut o p) (z, w)
  vanish {θ : Turf} (hθ : θ.Valid) (cut o : ℝ) {p : Page}
      {z : V 4} {w : View θ} (hw : w.Fine)
      (hz : w.r.dil (o-z 0) * w.frame.inv (sp z) ∉ tsupport p) :
    flash θ cut o p =ᶠ[𝓝 (z, w)] 0
  fd {θ : Turf} (hθ : θ.Valid) (cut o : ℝ) (p : Page)
      (z : V 4) {w v : View θ} (hw : w.Fine) (hr : v.r = 0) :
    fderiv ℝ (flash θ cut o p) (z, w) (0, v) =
      w.spot (o-z 0) (mask cut) (w.dcenter v) p (sp z) +
      w.spot (o-z 0) (dmask cut (w.pre v)) w.center p (sp z)
  bound {θ : Turf} (hθ : θ.Valid) {cut : ℝ} (hc : 0 < cut) {R : ℝ} (hR : 0 < R)
      {H : Set (View θ)} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine) :
    ∃ C, ∀ w ∈ H, ∀ (o : ℝ) (z : V 4), ∀ p, Page.In R p → ∀ k ≤ θ.S ^ 2,
      ‖iteratedFDeriv ℝ k (flash θ cut o p) (z, w)‖ ≤
        C * Real.exp ((k + 0.01 - w.r.m) * ((o-z 0) * w.r.κ)) * size (θ.S ^ 4) p
  cd_lead {θ : Turf} (hθ : θ.Valid) (cut : ℝ) (p : Page) (Δ : ℝ) (y : V 3)
      {w : View θ} (hw : w.Fine) : ContDiffAt ℝ ∞ (View.leadError cut p) (Δ, y, w)
  lead {θ : Turf} (hθ : θ.Valid) {cut : ℝ} (hc : 0 < cut)
      {H : Set (View θ)} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine)
      (k : ℕ) (A : ℝ) :
    ∃ C, ∀ w ∈ H, ∀ Δ : ℝ, -A ≤ Δ → ∀ y : V 3, ‖y‖ ≤ A → ∀ p,
      ‖iteratedFDeriv ℝ k (View.leadError (θ:=θ) cut p) (Δ, y, w)‖ ≤
        C * Real.exp (-0.45 * θ.α * Δ * w.r.κ) * size (k + θ.S ^ 4) p

class EmitAPI [Engine] : Prop where
  play {θ : Turf} (i : Input θ) (cut P : ℝ) (p) (t) (x) :
    i.play cut P p t x = emit θ cut P p (tx t x, i.view t)
  dplay {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P)
      (p dp) {i v : Input θ} {t} (hw : (i.view t).Well cut) (x) :
    i.dplay v cut P p dp t x =
      fderiv ℝ (emit θ cut P p) (tx t x, i.view t) (0, i.dview v t) +
        emit θ cut P dp (tx t x, i.view t)
  sum {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P)
      {p} (hp : Fed θ P p) {z : V 4} (hz : ‖sp z‖≤0.6)
      {w : View θ} (hw : w.Well cut) :
    let f := fun j : ℤ => flash θ cut (j * P) (p j)
    HasSum (fun j => f j (z, w)) (emit θ cut P p (z, w)) ∧
    HasSum (fun j => fderiv ℝ (f j) (z, w)) (fderiv ℝ (emit θ cut P p) (z, w))
  cd {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P)
      {k p} (hp : Plays θ P k p) {w : View θ} (hw : w.Well cut) (z : V 4) :
    ContDiffAt ℝ k (emit θ cut P p) (z, w)
  flat {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P)
      {k p} (hp : Plays θ P k p) {w : View θ} (hw : w.Well cut) (t : ℝ) :
    iteratedFDeriv ℝ k (emit θ cut P p) (w.frame.pt t, w) = 0
  bound {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {R} (hR : 0<R)
      {H : Set (View θ)} (hK : IsCompact H) (hw : ∀ w ∈ H, w.Well cut)
      {k η} (hk : Reach θ k η) :
    ∃ C, ∀ w ∈ H, ∀ z : V 4,
      ∀ p c, Cusp.tape θ P η R p c → ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (emit θ cut P p) (z, w)‖ ≤ C * Real.exp (η * |z 0|) * c
  off {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {R} (hR : 0<R)
      {H : Set (View θ)} (hK : IsCompact H) (hw : ∀ w ∈ H, w.Well cut)
      {δ} (hd : 0 < δ) {η : ℝ} (hn : 0 ≤ η) (he : η ≤ 0.001) :
    ∃ C, ∀ w ∈ H, ∀ z : V 4, ‖sp z‖ ≤ 0.6 → δ ≤ dist (sp z) (w.frame.X 0) →
      ∀ p c, Cusp.tape θ P η R p c → ∀ j ≤ θ.S ^ 2,
        ContDiffAt ℝ j (emit θ cut P p) (z, w) ∧
        ‖iteratedFDeriv ℝ j (emit θ cut P p) (z, w)‖ ≤ C * Real.exp (η * |z 0|) * c
  off_short {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {p}
      (hp : Fed θ P p) (hs : ShortTape p) {w : View θ} (hw : w.Well cut)
      {z : V 4} (hz : ‖sp z‖ ≤ 0.6) (hd : sp z ≠ w.frame.X 0) :
    ContDiffAt ℝ ∞ (emit θ cut P p) (z, w) ∧
    ∃ U ∈ 𝓝 (z, w), ∀ᶠ j : ℤ in cofinite, EqOn (flash θ cut (j * P) (p j)) 0 U
  foot {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {T}
      {i : Input θ} (hw : i.Well cut T) (v p dp) :
    i.Foot cut T (i.play cut P p) ∧ i.Foot cut T (i.dplay v cut P p dp)
  class_play {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {T}
      {k p} (hp : Plays θ P k p)
      {i : Input θ} (hw : i.Well cut T) (hc : i.u.Class k T) (hq : i.QClass k T) :
    (i.play cut P p).Class k T ∧
      ∀ t ∈ T, EqJet k (i.play cut P p).uncurry 0 (i.tip t)
  class_dplay {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {T}
      {k p dp} (hp : Plays θ P (k + 1) p) (hd : Plays θ P k dp)
      {i v : Input θ} (hw : i.Well cut T) (hc : i.u.Class (k + 1) T) (hq : i.QClass k T)
      (hvc : v.u.Class k T) (hvq : v.QClass k T) :
    (i.dplay v cut P p dp).Class k T ∧
      ∀ t ∈ T, EqJet k (i.dplay v cut P p dp).uncurry 0 (i.tip t)
  shift {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P)
      {p} (hp : Fed θ P p) (j : ℤ)
      {i : Input θ} {t} (hw : (i.view (t + j * P)).Well cut) :
    (i.shift (j * P)).play cut P (fun k => p (k + j)) t = i.play cut P p (t + j * P)
  dshift {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P)
      {p dp} (hp : Fed θ P p) (hd : Fed θ P dp) (j : ℤ)
      {i v : Input θ} {t} (hw : (i.view (t + j * P)).Well cut) :
    (i.shift (j * P)).dplay (v.shift (j * P)) cut P (fun k => p (k + j)) (fun k => dp (k + j)) t =
      i.dplay v cut P p dp (t + j * P)
  play_fold {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {n : ℕ} (hn : 0<n)
      {p} (hp : Fed θ P p)
      {i : Input θ} {t} (hw : (i.view t).Well cut) :
    i.play cut (n * P) (fold θ i.r P n p) t = i.play cut P p t
  dplay_fold {θ : Turf} (hθ : θ.Valid) {cut P : ℝ} (hP : 0<P) {n : ℕ} (hn : 0<n)
      {p dp} (hp : Fed θ P p) (hd : Fed θ P dp)
      {i v : Input θ} {t} (hw : (i.view t).Well cut) (hr : v.r = 0) :
    i.dplay v cut (n * P) (fold θ i.r P n p) (fold θ i.r P n dp) t = i.dplay v cut P p dp t

variable {k : ℕ} {P η R c : ℝ} {p : ℤ → Page}

lemma Reach.mono (h : Reach θ k η) {m} (hle : m ≤ k) : Reach θ m η :=
  ⟨h.nonneg, h.small, (add_le_add_left (by exact_mod_cast hle : (m : ℝ) ≤ k) _).trans h.enough⟩

lemma Plays.mono (h : Plays θ P k p) {m} (hle : m ≤ k) : Plays θ P m p := by
  rcases h with h | ⟨η, h, r⟩
  · exact .inl (h.mono hle)
  · exact .inr ⟨η, h.mono hle, r⟩

lemma fed (hp : Cusp.tape θ P η R p c) (hR : 0 < R) (he : η ≤ 0.001) : Fed θ P p :=
  ⟨_, hR, _, tape_mono hp hR le_rfl he⟩

lemma plays (hp : Cusp.tape θ P η R p c) (hR : 0 < R) (he : Reach θ k η) : Plays θ P k p :=
  .inr ⟨η, he, _, hR, _, hp⟩

lemma fed_zero : Fed θ P 0 :=
  ⟨1, zero_lt_one, 0, (tape_valid ..).zero⟩

lemma fed_const {f : Page} (hR : 0<R) (hf : Page.In R f) : Fed θ P (fun _ => f) :=
  ⟨_, hR, _, tape_const hf (by norm_num)⟩

lemma Fed.shift (hp : Fed θ P p) (j : ℤ) : Fed θ P (fun k => p (k + j)) := by
  obtain ⟨_, hR, _, hc⟩ := hp
  exact ⟨_, hR, _, tape_shift hc _⟩

lemma tape_single {f : Page} (hf : Page.In R f) (j : ℤ) :
    Cusp.tape θ P η R (Pi.single j f) (size (θ.S ^ 4) f * Real.exp (-η * |j * P|)) := by
  intro k
  rcases eq_or_ne j k with rfl | ne
  · rw [Pi.single_eq_same, mul_assoc, ← Real.exp_add]
    simpa using (show Page.ink (θ.S ^ 4) R f (size (θ.S ^ 4) f) from ⟨hf, le_rfl⟩)
  · rw [Pi.single_eq_of_ne ne.symm]
    apply (Page.ink_valid ..).mono (Page.ink_valid ..).zero
    exact mul_nonneg (mul_nonneg (size_nonneg ..) (Real.exp_pos _).le) (Real.exp_pos _).le

lemma fed_single {f : Page} (hR : 0<R) (hf : Page.In R f) (j : ℤ) :
    Fed θ P (Pi.single j f) :=
  ⟨_, hR, _, tape_single hf _⟩

@[simp] lemma flash_zero (θ) (cut o) : flash θ cut o 0 = 0 := by
  ext z : 1
  simp [flash, View.strike, View.spot, hit]

variable [Engine] [EmitAPI]

namespace Input
open SmoothBranching.Cusp.Input

def cam (i : Input θ) (o : ℝ) (W : ℝ → Word) (t : ℝ) : Word :=
  i.r.moveIn (o-t) (W t)

def edge (i v : Input θ) (cut o : ℝ) (p : Page) (z : V 4) :=
  (i.view (z 0)).spot (o-z 0) (dmask cut (i.pre v (z 0))) (i.center (z 0)) p (sp z)

variable {cut : ℝ} {i v : Input θ} {z : V 4}

omit [Engine] [EmitAPI] in
lemma packet_spot (i : Input θ) (cut o : ℝ) (W : ℝ → Word) (p : Page) (z) :
    i.packet cut o (i.cam o W) (Dv θ.L p) z =
      (i.view (z 0)).spot (o-z 0) (mask cut) (W (z 0)) p (sp z) := by
  unfold packet
  rw [unchart, sp_tx]
  rfl

lemma sum_play (hθ : θ.Valid) (hP : 0 < P)
    (hp : Fed θ P p) (hw : (i.view (z 0)).Well cut) (hz : ‖sp z‖≤0.6) :
    HasSum (fun j : ℤ =>
      i.packet cut (j * P) (i.cam (j * P) i.center) (Dv θ.L (p j)) z)
      ((i.play cut P p).uncurry z) := by
  simp_rw [packet_spot]
  rw [Ground.uncurry_apply, EmitAPI.play, tx_sp]
  exact (EmitAPI.sum hθ hP hp hz hw).1

lemma sum_dplay [FlashAPI] (hθ : θ.Valid) (hP : 0 < P)
    {dp} (hp : Fed θ P p) (hd : Fed θ P dp) (hr : v.r = 0)
    (hw : (i.view (z 0)).Well cut) (hz : ‖sp z‖≤0.6) :
    HasSum (fun j : ℤ =>
      i.packet cut (j * P) (i.cam (j * P) (i.dcenter v)) (Dv θ.L (p j)) z +
        i.edge v cut (j * P) (p j) z +
        i.packet cut (j * P) (i.cam (j * P) i.center) (Dv θ.L (dp j)) z)
      ((i.dplay v cut P p dp).uncurry z) := by
  simp_rw [packet_spot]
  rw [Ground.uncurry_apply, EmitAPI.dplay hθ hP p dp hw, tx_sp]
  have a := (ContinuousLinearMap.apply ℝ (Ten ℝ) ((0 : V 4), i.dview v (z 0))).hasSum
    (EmitAPI.sum hθ hP hp hz hw).2
  simp only [ContinuousLinearMap.apply_apply, FlashAPI.fd hθ _ _ _ _ hw.toFine
    (show (i.dview v (z 0)).r = 0 from hr)] at a
  exact a.add (EmitAPI.sum hθ hP hd hz hw).1

end Input

lemma emit_single (hθ : θ.Valid) (hP : 0 < P) {f : Page} (hR : 0<R) (hf : Page.In R f)
    {cut} {z : V 4} (hz : ‖sp z‖ ≤0.6) {w : View θ} (hw : w.Well cut) (j : ℤ) :
    emit θ cut P (Pi.single j f) (z, w) = flash θ cut (j * P) f (z, w) := by
  apply (EmitAPI.sum hθ hP (fed_single hR hf j) hz hw).1.unique
  simpa only [Pi.single_eq_same] using hasSum_single
    (f := fun k : ℤ => flash θ cut (k * P) ((Pi.single j f : ℤ → Page) k) (z, w)) j
    (fun k h => by simp [h]) (SummationFilter.unconditional ℤ)

omit [Engine] [EmitAPI]
lemma mask_cd (cut : ℝ) : ContDiff ℝ ∞ (mask cut) := by
  unfold mask
  apply contDiff_prod
  intro i _
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (((contDiff_apply ℝ ℝ i).div_const _).pow 2)))

lemma mask_one {cut : ℝ} (hc : 0 < cut) {x : V 3} (hx : ‖x‖≤cut/2) :
    mask cut x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have h : |x i / cut| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    exact (norm_le_pi_norm x i).trans (hx.trans (by linarith))
  apply Real.smoothTransition.one_of_one_le
  rw [abs_le] at h
  nlinarith

lemma mask_zero {cut : ℝ} (hc : 0 < cut) {x : V 3} (hx : cut ≤ ‖x‖) :
    mask cut x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, cut ≤ |x i| := by
    by_contra! hh
    exact (pi_norm_lt_iff hc).mpr hh |>.not_ge hx
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Real.smoothTransition.zero_of_nonpos
  have h : 1 ≤ |x i / cut| := by rw [abs_div, abs_of_pos hc, le_div_iff₀ hc, one_mul]; exact hi
  rw [le_abs] at h
  rcases h with h | h <;> nlinarith

end Cusp
end

/-!
# Horizontal derivatives and playback pairs

The finite jet reads differentiated in time (also tangent reads).
Express the Cauchy-data pair of a play using just first-order jet reads,
and similarly for its tangent.
-/

section
namespace Jar
open SmoothBranching

open scoped SmoothBranching.FastInstances

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

lemma step_step (a : Jar ι (n + 2) E) (v w : ι → ℝ) :
    step (step a v) w = step (step a w) v := by
  simp only [step, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]
  have h : up j (up i a) = up i (up j a) := by
    funext s
    simp [up, Multiset.cons_swap i j]
  rw [h]

lemma add_step (a b : Jar ι (n + 1) E) (v : ι → ℝ) :
    step (a + b) v = step a v + step b v := by
  simp [step, smul_add, Finset.sum_add_distrib]

lemma hdr_step {a : ℝ → Jar ι (n + 1) E} {v : ℝ → (ι → ℝ)} {t a' v'}
    (ha : HasDerivAt a a' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => step (a s) (v s))
      (step a' (v t) + step (a t) v') t := by
  unfold step
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((hasDerivAt_pi.mp hv) i).smul
    ((up (E := E) (n := n) i).hasFDerivAt.comp_hasDerivAt _ ha)

end Jar
end

namespace Cusp
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}

variable {n : ℕ}

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℝ → E × F} {v : E × F} {t : ℝ}

private lemma proj₁ (h : HasDerivAt x v t) :
    HasDerivAt (fun t => (x t).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

private lemma proj₂ (h : HasDerivAt x v t) :
    HasDerivAt (fun t => (x t).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

end

namespace Lens

def roll (p : Lens θ (n + 1) × Slots θ) := p.1.step p.2

lemma cd_roll {k : ℕ∞ω} : ContDiff ℝ k (roll (θ:=θ) (n := n)) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_step contDiffAt_fst contDiffAt_snd

lemma fd_roll (a b : Lens θ (n + 1)) (w v : Slots θ) :
    fderiv ℝ roll (a, w) (b, v) =
      (0, v, b.g.step (w.frame.pt 1) + a.g.step (v.frame.pt 0)) := by
  let x (t : ℝ) := (a + t • b, w + t • v)
  have h0 : x 0 = (a, w) := by simp [x]
  have hd : HasDerivAt x (b, v) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w)
  rw [← h0]
  apply ((cd_roll.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 hd).unique
  refine (hasDerivAt_const _ _).prodMk ((proj₂ hd).prodMk ?_)
  have e := Jar.hdr_step (proj₂ (proj₂ (proj₁ hd)))
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).tx
      (lin_hasDerivAt (Slot.lin_X 0) (proj₁ (proj₂ hd))))
  rw [h0] at e
  exact e

end Lens

namespace Input
open SmoothBranching.Cusp.Input

variable {i v : Input θ} {t : ℝ} {w dw : Slots θ}

lemma hdr_dlens
    (h : ContDiffAt ℝ (n + 2 : ℕ) i.g (i.tip t))
    (hv : ContDiffAt ℝ (n + 1 : ℕ) v.g (i.tip t))
    (hq : HasDerivAt i.q w t)
    (hd : HasDerivAt v.q dw t) :
    HasDerivAt (i.dlens v n)
      (fderiv ℝ Lens.roll (i.lens (n + 1) t, w) (i.dlens v (n + 1) t, dw)) t := by
  rw [Lens.fd_roll]
  refine (hasDerivAt_const _ _).prodMk (hd.prodMk ?_)
  have ht : HasDerivAt i.tip (w.frame.pt 1) t :=
    (hasDerivAt_id' t).tx (lin_hasDerivAt (Slot.lin_X _) (proj₁ hq))
  have ha : HasDerivAt (fun s => (v.frame s).pt 0) (dw.frame.pt 0) t :=
    (hasDerivAt_const _ _).tx (lin_hasDerivAt (Slot.lin_X _) (proj₁ hd))
  simp only [Lens.g, lens, dlens, Jar.add_step, add_assoc]
  rw [Jar.step_step]
  exact (Jar.hdr hv ht rfl).add (Jar.hdr_step (Jar.hdr h ht rfl) ha)

lemma view_dlens
    (h : ContDiffAt ℝ (n + 1 : ℕ) i.g (i.tip t))
    (hv : ContDiffAt ℝ n v.g (i.tip t)) :
    (i.dlens v n t).view = i.dview v t := by
  have hu := h.snd.differentiableAt (by simp)
  have a := (Lens.viewL (n := n) (θ:=θ)).hasFDerivAt.comp_hasDerivAt 0 (lens_var h hv)
  change HasDerivAt (fun s => ((i + s•v).lens n t).view) _ _ at a
  simp only [view_lens] at a
  exact a.unique (view_var hu hv.snd.continuousAt)

end Input

/-- Velocity read from a first-order lens and slot derivative. -/
def Lens.track (a : Lens θ 1 × Slots θ) : View θ :=
  (Lens.roll (n := 0) a).view

lemma Lens.cd_track {k : ℕ∞ω} :
    ContDiff ℝ k (Lens.track (θ:=θ)) :=
  Lens.cd_view.comp Lens.cd_roll

namespace Input
open SmoothBranching.Cusp.Input

variable {i v : Input θ} {t : ℝ} {w dw : Slots θ}

lemma hdr_view (h : ContDiffAt ℝ 1 i.g (i.tip t)) (hq : HasDerivAt i.q w t) :
    HasDerivAt i.view (Lens.track (i.lens 1 t, w)) t := by
  have a := (Lens.viewL (n := 0) (θ:=θ)).hasFDerivAt.comp_hasDerivAt _ (hdr_lens (n := 0) h hq)
  change HasDerivAt (fun s => (i.lens 0 s).view) _ _ at a
  simp only [view_lens] at a
  exact a

lemma hdr_dview (h : ContDiffAt ℝ 2 i.g (i.tip t))
    (hv : ContDiffAt ℝ 1 v.g (i.tip t))
    (hq : HasDerivAt i.q w t)
    (hd : HasDerivAt v.q dw t) :
    HasDerivAt (i.dview v)
      (fderiv ℝ Lens.track (i.lens 1 t, w) (i.dlens v 1 t, dw)) t := by
  have ht : HasDerivAt i.tip (w.frame.pt 1) t :=
    (hasDerivAt_id' t).tx (lin_hasDerivAt (Slot.lin_X _) (proj₁ hq))
  let L := Lens.viewL (θ:=θ) (n := 0)
  change HasDerivAt _ (fderiv ℝ (L ∘ Lens.roll) _ _) _
  rw [(L.hasFDerivAt.comp _ (Lens.cd_roll.differentiable one_ne_zero _).hasFDerivAt).fderiv]
  apply (L.hasFDerivAt.comp_hasDerivAt _ (hdr_dlens (n := 0) h hv hq hd)).congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually (h.eventually (by decide)),
    ht.continuousAt.eventually (hv.eventually (by decide))] with s a b
  exact (view_dlens (n := 0) (a.of_le (by decide)) (b.of_le (by decide))).symm

end Input

variable {cut P : ℝ} {i v : Input θ} {t : ℝ}

/-- The spacetime and value data. -/
abbrev Sample (θ : Turf) := V 4 × View θ

lemma plays_three (hθ : θ.Valid) (P) (p) : Plays θ P 3 p := by
  left
  have h : (100 : ℝ) ≤ θ.S := by upar at hθ.tower
  constructor
  · norm_num
  · exact le_rfl
  · push_cast; linarith

namespace Input
open SmoothBranching.Cusp.Input

def sample (i : Input θ) (t : ℝ) (x : V 3) : Sample θ := (tx t x, i.view t)

def delta (i v : Input θ) (t : ℝ) : Sample θ := (0, i.dview v t)

def speed (i : Input θ) (t : ℝ) : Sample θ :=
  (tx 1 0, Lens.track (i.lens 1 t, deriv i.q t))

def dspeed (i v : Input θ) (t : ℝ) : Sample θ :=
  (0, fderiv ℝ Lens.track (i.lens 1 t, deriv i.q t) (i.dlens v 1 t, deriv v.q t))

lemma hdr_sample (h : ContDiffAt ℝ 1 i.g (i.tip t))
    (hq : DifferentiableAt ℝ i.q t) (x) :
    HasDerivAt (fun s => i.sample s x) (i.speed t) t :=
  ((hasDerivAt_id' _).tx (hasDerivAt_const _ _)).prodMk (hdr_view h hq.hasDerivAt)

lemma hdr_delta (h : ContDiffAt ℝ 2 i.g (i.tip t))
    (hv : ContDiffAt ℝ 1 v.g (i.tip t))
    (hq : DifferentiableAt ℝ i.q t)
    (hd : DifferentiableAt ℝ v.q t) :
    HasDerivAt (i.delta v) (i.dspeed v t) t :=
  (hasDerivAt_const ..).prodMk (hdr_dview h hv hq.hasDerivAt hd.hasDerivAt)

variable [Engine] [EmitAPI]

lemma play_dt (hθ : θ.Valid) (hP : 0<P) (hw : (i.view t).Well cut)
    (h : ContDiffAt ℝ 1 i.g (i.tip t))
    (hq : DifferentiableAt ℝ i.q t) (p x) :
    (i.play cut P p).dt t x =
      fderiv ℝ (emit θ cut P p) (i.sample t x) (i.speed t) := by
  unfold Ground.dt
  simp_rw [EmitAPI.play]
  have hd : DifferentiableAt ℝ (emit θ cut P p) (i.sample t x) :=
    (EmitAPI.cd hθ hP (plays_three hθ P p) hw (tx t x)).differentiableAt (by decide)
  exact (hd.hasFDerivAt.comp_hasDerivAt _ (hdr_sample h hq x)).deriv

lemma dplay_dt (hθ : θ.Valid) (hP : 0<P) (hw : (i.view t).Well cut)
    (h : ContDiffAt ℝ 2 i.g (i.tip t))
    (hv : ContDiffAt ℝ 1 v.g (i.tip t))
    (hq : DifferentiableAt ℝ i.q t)
    (hd : DifferentiableAt ℝ v.q t) (p dp x) :
    (i.dplay v cut P p dp).dt t x =
      fderiv ℝ (fderiv ℝ (emit θ cut P p)) (i.sample t x) (i.speed t) (i.delta v t) +
      fderiv ℝ (emit θ cut P p) (i.sample t x) (i.dspeed v t) +
      fderiv ℝ (emit θ cut P dp) (i.sample t x) (i.speed t) := by
  have hs := hdr_sample (h.of_le (by decide)) hq x
  have cd a : ContDiffAt ℝ 3 (emit θ cut P a) (i.sample t x) :=
    EmitAPI.cd hθ hP (plays_three hθ P a) hw (tx t x)
  have hfd : DifferentiableAt ℝ (fderiv ℝ (emit θ cut P p)) (i.sample t x) :=
    ((cd p).fderiv_right (m := 2) le_rfl).differentiableAt (by decide)
  have h1 := (hfd.hasFDerivAt.comp_hasDerivAt _ hs).clm_apply (hdr_delta h hv hq hd)
  have h2 := ((cd dp).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hs
  apply HasDerivAt.deriv
  apply (h1.add h2).congr_of_eventuallyEq
  filter_upwards [hs.continuousAt.snd.eventually hw.eventually] with s hw
  exact EmitAPI.dplay hθ hP p dp hw x

lemma play_var (hθ : θ.Valid) (hP : 0<P) (hw : (i.view t).Well cut)
    (h : DifferentiableAt ℝ i.u.uncurry (i.tip t))
    (hv : ContinuousAt v.u.uncurry (i.tip t))
    (p dp x) :
    HasDerivAt (fun c : ℝ => (i + c•v).play cut P (p + c•dp) t x)
      (i.dplay v cut P p dp t x) 0 := by
  rw [EmitAPI.dplay hθ hP _ _ hw]
  simp_rw [EmitAPI.play, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
  let f (c : ℝ) := (tx t x, (i + c•v).view t)
  have h0 : (tx t x, i.view t) = f 0 := by simp [f]
  have hdr a : HasDerivAt (fun c => emit θ cut P a (f c))
      (fderiv ℝ (emit θ cut P a) (tx t x, i.view t) (0, i.dview v t)) 0 := by
    have cd := EmitAPI.cd hθ hP (plays_three hθ P a) hw (tx t x)
    rw [h0] at cd ⊢
    exact (cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const _ _).prodMk (view_var h hv))
  apply (hdr p).add
  simpa [← h0] using! (hasDerivAt_id' (0 : ℝ)).smul (hdr dp)

end Input

end Cusp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

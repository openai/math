module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.ExteriorAtlas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Pipe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeExteriorAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Finite.List
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# Glued optical decoder on an enlarged exterior

Implementation details for `Pipes`.

* Use central sky charts on the interior leg through its exit (`future`)
  and exterior infinite leg (`outer`); their decoders give labels that
  match on the overlap.
* Splice these labels all the way back to the enlarged exterior
  buffer, pairing them with exterior time. `Line.map`. Show local
  diffeomorphic, optical (via the native chart optical formula
  and change of clock), globally injective on the patch.
* Inverse gives coordinate parametrization. The ray is seen in the
  enlarged exterior from its entrance onward; while coming in from
  large radii it runs to the overlap with radius strictly decreasing,
  improving on any entrance in the collar.
* Thus about any central label find a `Launch`, product of forward
  times and small closed label box covered by this chart.
* `growth`: at high roughness truncating the pipe at age D log K
  costs any prescribed small power through prescribed derivatives.
  Large-age costs are precisely why we use the *base* optical
  coordinates in the WKB iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Plumbing

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology
open Cyl ER Cyl.Cone

open StableAttractors.Extensions

variable {c : Source.Config}

lemma fd_inv {f g : X 4 → X 4} {x y} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g y) (hxy : f x = y) (he : g ∘ f =ᶠ[𝓝 x] id) :
    Function.LeftInverse (fderiv ℝ g y) (fderiv ℝ f x) := by
  subst y
  intro v
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hg hf, he.fderiv_eq, fderiv_id]
  rfl

lemma gap_cont {s : Station c} (hs : s.Good) {i} {x} (hg : 0 < gap (s.H i) x) :
    ContinuousAt (gap (s.H i)) x := by
  have ho := hs.bg.geometry.geo.horizon i
  have hp : 0 < rad x := lt_trans (by norm_num) ((ho.range _ trivial).1.trans (sub_pos.mp hg))
  exact continuous_rad.continuousAt.sub (ho.reg x trivial hp).continuousAt

/-! ### The native charts -/

/-- A line, its cone charts, one stereographic choice. -/
structure Line (s : Station c) (R : ℝ) (k : ℕ∞) where
  one : 1 ≤ k
  reg : Good (k + 1) s.G
  cone : ConeTube s.G s.H R
  b : Bool
  a : ℝ → X 3
  axis : IsLine ⊤ s.G R a

namespace Line

variable {s : Station c} {R : ℝ} {k : ℕ∞} (L : Line s R k)

lemma line : IsLine 1 s.G R L.a := L.axis.one le_top

-- Labels z : X 3 in this file are triples (vertex time, stereographic coordinates).
-- X.cons t z prepends the observation time (chart time).

def src (z : X 3) := vertex L.a (z 0)
def dir (z : X 3) : X 3 := unstereo L.b (X.tail z)
def fire (z : X 3) := start s.G L.a (z 0) (L.dir z)
def born (z : X 3) := birth s.G (z 0) (L.fire z)

def path (l : Leg) (z : X 3) := hit s.G l L.a (z 0) (L.dir z)
def span (l : Leg) (z : X 3) := times s.G l L.a (z 0) (L.dir z)
def chart (l : Leg) := coord s.G l L.a L.b
def shoot (l : Leg) := param s.G l L.a L.b
def index (z : X 3) := (z 0, L.dir z)

variable {l : Leg} {z : X 3} {t : ℝ}

lemma src_mem (z) : L.src z ∈ tube R := by
  exact tube_mem_cons.mpr (L.line.bound _)

lemma unit (z) : L.dir z ∈ shell 3 := (unstereo_mem ..).1

lemma exits (z) : Exits s.G (z 0) (L.fire z) := by
  simpa only [fire, start, src, vertex, X.cons_zero] using
    L.cone.shot_exits (L.src_mem z) (L.unit z)

include L in
lemma low : Good 3 s.G := L.cone.good.of_le (by decide)

lemma window (ht : t ∈ L.span l z) :
    Window s.G l.side (z 0) t (L.fire z) :=
  Leg.times_window (L.exits z) ht

lemma region (ht : t ∈ L.span l z) :
    L.path l z t ∈ l.region s.H :=
  L.cone.region L.line (L.unit z) ht

lemma shoot_eq (l z t) : L.shoot l (X.cons t z) = L.path l z t := by
  have : X.cons t z 1 = z 0 := X.cons_succ t z 0
  rw [shoot, param, X.cons_zero, X.tail_cons, this]; rfl

lemma path_time (l z t) : L.path l z t 0 = t := by simp [path, hit, Ray.event]

lemma decoded (ht : t ∈ L.span l z) (hn : l.Away (z 0) t) :
    decode s.G l L.a (L.path l z t) = L.index z :=
  Prod.ext (L.cone.emit_hit L.line (L.unit z) ht) (L.cone.sky_hit L.line (L.unit z) ht hn)

def vel (l : Leg) (z : X 3) (t : ℝ) : X 4 :=
  Ray.event 1 (Ray.rhs (s.G l.side) 0 t (ride s.G l L.a (z 0) (L.dir z) t))

lemma vel_time (l z t) : L.vel l z t 0 = 1 := by simp [vel, Ray.event]

lemma valid (ht : t ∈ L.span l z) :
    Ray.Good (s.G l.side) 0 t (ride s.G l L.a (z 0) (L.dir z) t) :=
  (L.exits z).good L.low (L.window ht)

lemma path_d (ht : t ∈ L.span l z) :
    HasDerivAt (L.path l z) (L.vel l z t) t := by
  have h := (L.exits z).hasDerivAt L.low (L.window ht)
  exact (hasDerivAt_id' t).xcons h.fst_val

lemma future (ht : t ∈ L.span l z) :
    Future (s.G l.side (L.path l z t)) dtCov (L.vel l z t) :=
  (L.valid ht).future_base le_rfl

lemma vel_ne (l z t) : L.vel l z t ≠ 0 := by
  intro e
  simpa [e] using L.vel_time l z t

lemma temp (ht : t ∈ L.span l z) :
    Temporal (s.G l.side (L.path l z t)) :=
  (L.cone.good.good l.side _ ((L.exits z).mem L.low (L.window ht))).eventually_temporal.self_of_nhds

/-- Native inverse chart facts. -/
lemma patch (ht : t ∈ L.span l z) (hn : l.Away (z 0) t) :
    let x := L.path l z t
    let y := X.cons t z
    CAt k (L.shoot l) y ∧ CAt k (L.chart l) x ∧
    (L.chart l ∘ L.shoot l =ᶠ[𝓝 y] id) ∧ (L.shoot l ∘ L.chart l =ᶠ[𝓝 x] id) := by
  dsimp only
  rw [← L.shoot_eq]
  have n1 : X.cons t z 1 = z 0 := X.cons_succ t z 0
  refine L.cone.patch L.line L.reg _ _ ((L.axis.reg _).lower le_top) ?_ ?_
  · rw [n1, X.tail_cons, X.cons_zero]
    exact ht
  · rw [n1, X.cons_zero]; exact hn

lemma charted (ht : t ∈ L.span l z) (hn : l.Away (z 0) t) :
    L.chart l (L.path l z t) = X.cons t z := by
  rw [← L.shoot_eq]
  exact (L.patch ht hn).2.2.1.eq_of_nhds

lemma chart_inj (ht : t ∈ L.span l z) (hn : l.Away (z 0) t) :
    Function.Injective (fderiv ℝ (L.chart l) (L.path l z t)) := by
  obtain ⟨hp, hq, _, he⟩ := L.patch ht hn
  exact (fd_inv (hq.diff L.one) (hp.diff L.one) (L.charted ht hn) he).injective

lemma chart_vel (ht : t ∈ L.span l z) (hn : l.Away (z 0) t) :
    (fderiv ℝ (L.chart l) (L.path l z t)) (L.vel l z t) = X.cons 1 0 := by
  have d := (((L.patch ht hn).2.1.diff L.one).hasFDerivAt.comp_hasDerivAt _ (L.path_d ht))
  have d' : HasDerivAt (fun u => X.cons u z) (X.cons 1 0) t :=
    (hasDerivAt_id' t).xcons (hasDerivAt_const _ z)
  apply d.unique
  apply d'.congr_of_eventuallyEq
  filter_upwards [d'.continuousAt.eventually (L.patch ht hn).2.2.1] with u hu
  rw [Function.comp_apply, ← L.shoot_eq]
  exact hu

lemma kernel (ht : t ∈ L.span l z) (hn : l.Away (z 0) t) {v : X 4}
    (hv : X.tail ((fderiv ℝ (L.chart l) (L.path l z t)) v) = 0) :
    ∃ a : ℝ, v = a • L.vel l z t := by
  refine ⟨(fderiv ℝ (L.chart l) (L.path l z t)) v 0, L.chart_inj ht hn ?_⟩
  rw [map_smul, L.chart_vel ht hn]
  exact X.ext_tail (by simp) (by simp [hv])

end Line

/-! ### Optical criterion -/

lemma component {f : X 4 → X 4} {x} (hf : DifferentiableAt ℝ f x) (v : X 4) (i : Fin 4) :
    (fderiv ℝ f x v) i = fderiv ℝ (fun y => f y i) x v := by
  rw [fderiv_apply hf]; rfl

lemma fd_time {f : X 4 → X 4} {x} (hf : DifferentiableAt ℝ f x)
    (he : ∀ y, f y 0 = y 0) (v) : (fderiv ℝ f x v) 0 = v 0 := by
  rw [component hf, funext he]
  exact DFunLike.congr_fun ((ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).fderiv (x := x)) v

lemma clockForm (f : X 4 → X 4) (x v : X 4) :
    (fderiv ℝ f x v) 0 = jac f x 0 ⬝ᵥ v := by rw [← jac_mv]; rfl

lemma dotGrad (f : X 4 → ℝ) (x v : X 4) :
    grad4 f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dotProduct_comm, fderiv_eq_sum]
  rfl

/-- Properties of a label differential:
* its kernel consists of causal vectors (in fact null),
* the metric dual of its first row lies in the kernel.
Invariant under change of clock; gives the optical identities for the inverse
metric (`null`) *and* local invertibility after adjoining any valid clock (`inj`). -/
structure Optical (g : Mat 4) (D : X 4 → X 3) : Prop where
  causal (v) : D v = 0 → g.bil v v ≤ 0
  phase : ∃ w, D w = 0 ∧ ∀ v, D v 0 = g.bil v w

lemma Optical.pull {g : Mat 4} {D : X 4 → X 3} (h : Optical g D) {M : Mat 4} (hm : M.det ≠ 0) :
    Optical (g.pull M) (D ∘ M.mv) := by
  constructor
  · intro v hv; rw [Mat.pull_bil]; exact h.causal _ hv
  · obtain ⟨w, hw, hp⟩ := h.phase
    refine ⟨M.inv.mv w, by rw [Function.comp_apply, Mat.mv_inv_mv hm, hw], fun v => ?_⟩
    rw [Function.comp_apply, hp, Mat.pull_bil, Mat.mv_inv_mv hm]

def Rows (f : X 4 → X 4) (x : X 4) := X.tail ∘ fderiv ℝ f x

lemma Optical.null {g : Mat 4} {f : X 4 → X 4} {x}
    (h : Optical g (Rows f x)) (ht : Temporal g) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    g.inv.bil (grad4 (fun y => f y (Fin.succ 0)) x) (grad4 (fun y => f y i.succ) x) = 0 := by
  obtain ⟨w, hw, hp⟩ := h.phase
  rw [Mat.bil_eq_dot, dotGrad, ← component hf]
  unfold Rows at hp
  simp only [Function.comp_apply, X.tail_apply] at hp
  rw [hp, ht.isMetric.bil_inv_mv_left, dotGrad, ← component hf]
  exact congrFun hw i

lemma Optical.inj {g : Mat 4} {f : X 4 → X 4} {x}
    (h : Optical g (Rows f x)) (ht : Temporal g) (hf : DifferentiableAt ℝ f x)
    (he : ∀ x, f x 0 = x 0) :
    Function.Injective (fderiv ℝ f x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv; by_contra hn
  apply (h.causal v (by simp [Rows, hv])).not_gt
  apply ht.pos hn
  simpa [dtCov, hv] using (fd_time hf he v).symm

variable {s : Station c} {R : ℝ} {k : ℕ∞}
namespace Line
variable (L : Line s R k) {l : Leg} {z : X 3} {t : ℝ}

lemma optical (ht : t ∈ L.span l z) (hn : l.Away (z 0) t) :
    Optical (s.G l.side (L.path l z t)) (Rows (L.chart l) (L.path l z t)) := by
  constructor
  -- Kernel generated by ray velocity; the native optical formula gives
  -- metric dual of the vertex-time row also along this direction.
  · intro v hv
    obtain ⟨a, rfl⟩ := L.kernel ht hn hv
    rw [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (L.future ht).1
  · let G := s.G l.side
    let p := ride s.G l L.a (z 0) (L.dir z) t
    let d := (s.G .inner (L.src z)).skyQ (L.dir z) ⬝ᵥ X.cons 1 (_root_.deriv L.a (z 0))
    have hr : Ray.Good G 0 t p := L.valid ht
    refine ⟨(-d⁻¹) • Ray.velocity G 0 t p, ?_, ?_⟩
    · have he : L.vel l z t = _ := hr.base
      rw [← inv_smul_eq_iff₀ hr.tick_pos.ne'] at he
      rw [← he]
      simp [Rows, L.chart_vel ht hn]
    · intro v
      simp only [Rows, Function.comp_apply, X.tail_apply]
      rw [component ((L.patch ht hn).2.1.diff L.one)]
      have emit : (fun x => L.chart l x (Fin.succ 0)) = Cone.emit s.G l L.a := by
        funext x; rw [chart, coord, X.cons_succ, X.cons_zero]
      rw [emit, path, L.cone.optical L.line (L.unit z) ht hn, Mat.bil_smul_right, Mat.bil_eq_dot]
      change (- Ray.momentum G 0 t p ⬝ᵥ v) / d =
        -d⁻¹ * (v ⬝ᵥ (G (Ray.event t p)).mv _)
      rw [hr.mv_velocity, neg_dotProduct, dotProduct_comm]
      ring

/-! ### The outgoing path in the inner chart -/

variable {t' : ℝ}

/-- First-overlap time. -/
def seam (z : X 3) := rimTime s.G 0.5 (z 0) (L.fire z)

lemma half_ok : (0.5 : ℝ) ∈ Icc 0.5 1 := by constructor <;> norm_num

lemma seam_span (z) : L.seam z ∈ L.span .future z :=
  Ioc_subset_Icc_self <| (L.exits z).rimTime_mem L.low half_ok

lemma seam_rad (z) : rad (L.path .future z (L.seam z)) = 0.5 := by
  simp only [rad, path, hit, Ray.event, X.tail_cons]
  exact ((L.exits z).len_eq_iff L.low half_ok (L.seam_span z).2).mpr rfl

lemma sub (ht : t ∈ L.span .future z) (ht' : t' ∈ L.span .future z) :
    Icc t t' ⊆ L.span .future z :=
  Icc_subset_Icc ht.1 ht'.2

variable {r : Rim} (H : r.Atlas s)
include H

lemma rho_d (ht : t ∈ L.span .future z) : DifferentiableAt ℝ (r.ρ ∘ L.path .future z) t :=
  ((H.reg _ (L.region ht)).diff le_top).comp _ (L.path_d ht).differentiableAt

lemma rho_neg (ht : t ∈ L.span .future z) (hne : r.ρ (L.path .future z t) ≤ r.B) :
    deriv (r.ρ ∘ L.path .future z) t < 0 := by
  have hf := (((H.reg _ (L.region ht)).diff le_top).hasFDerivAt.comp_hasDerivAt _ (L.path_d ht))
  have hp := ((L.temp ht).isTime_iff.mp (H.radial _ ⟨L.region ht, hne⟩))
    _ (L.future ht) (L.vel_ne _ _ _)
  rwa [neg_dotProduct, dotGrad, ← hf.deriv, neg_pos] at hp

lemma decreases (ht : t ∈ L.span .future z) (hne : r.ρ (L.path .future z t) ≤ r.B)
    (ht' : t' ∈ L.span .future z) (hlt : t < t') :
    r.ρ (L.path .future z t') < r.ρ (L.path .future z t) :=
  OneWay.deriv_down hlt
    (fun _ hu => (L.rho_d H (L.sub ht ht' hu)).hasDerivAt)
    (fun _ hu e => L.rho_neg H (L.sub ht ht' hu) (e.le.trans hne)) le_rfl

lemma decreases_le (ht : t ∈ L.span .future z) (hne : r.ρ (L.path .future z t) ≤ r.B)
    (ht' : t' ∈ L.span .future z) (hle : t ≤ t') :
    r.ρ (L.path .future z t') ≤ r.ρ (L.path .future z t) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact (L.decreases H ht hne ht' hlt).le

lemma stays (ht : t ∈ L.span .future z) (hne : r.ρ (L.path .future z t) ≤ r.B)
    (ht' : t' ∈ L.span .future z) (hle : t ≤ t') : L.path .future z t' ∈ r.near :=
  ⟨L.region ht', (L.decreases_le H ht hne ht' hle).trans hne⟩

def clock (r : Rim) (z : X 3) (t : ℝ) := r.out (L.path .future z t) 0

lemma clock_d (ht : t ∈ L.span .future z) (hne : r.ρ (L.path .future z t) ≤ r.B) :
    DifferentiableAt ℝ (L.clock r z) t ∧ 0 < deriv (L.clock r z) t := by
  have hm : L.path .future z t ∈ r.near := ⟨L.region ht, hne⟩
  have hf := (((ContinuousLinearMap.proj 0).hasFDerivAt).comp_hasDerivAt t
    ((H.out_d hm).hasFDerivAt.comp_hasDerivAt _ (L.path_d ht)))
  change HasDerivAt (L.clock r z) (fderiv ℝ r.out _ _ 0) t at hf
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.deriv, clockForm]
  exact (L.temp ht).isTime_iff.mp (H.time _ hm) _ (L.future ht) (L.vel_ne _ _ _)

lemma clock_lt (ht : t ∈ L.span .future z) (hne : r.ρ (L.path .future z t) ≤ r.B)
    (ht' : t' ∈ L.span .future z) (hlt : t < t') :
    L.clock r z t < L.clock r z t' := by
  have hc := fun u (hu : u ∈ Icc t t') =>
    L.clock_d H (L.sub ht ht' hu) (L.stays H ht hne (L.sub ht ht' hu) hu.1).2
  exact OneWay.deriv_up hlt (fun u hu => (hc u hu).1.hasDerivAt) (fun u hu _ => (hc u hu).2)
    le_rfl

lemma seam_clock (z) : L.clock r z (L.seam z) = L.born z := by
  have hm : L.path .future z (L.seam z) ∈ over := by
    constructor <;> rw [L.seam_rad]; norm_num
  rw [clock, (H.out_eq _ hm).eq_of_nhds, cross, X.cons_zero, Cyl.r, L.seam_rad, L.path_time]
  rfl

lemma before (ht : t ∈ L.span .future z) (hne : 1 < r.ρ (L.path .future z t)) :
    t < L.seam z := by
  apply ((L.exits z).len_lt_iff L.low half_ok ht.2).mp
  have hr : rad (L.path .future z t) < 0.5 := lt_of_not_ge fun hn =>
    hne.not_ge ((H.over _ (L.region ht)).mp ⟨hn, L.region ht⟩)
  simp only [rad, path, hit, Ray.event, X.tail_cons] at hr
  exact hr

/-! ### Glued decoder and points with labels -/

def read (r : Rim) : X 4 → ℝ × X 3 :=
  Rim.splice (decode s.G .outer L.a) (decode s.G .future L.a ∘ r.back)

def map (r : Rim) (x : X 4) : X 4 :=
  X.cons (x 0) (X.cons (L.read r x).1 (stereo L.b (L.read r x).2))

/-- Event in the open domain of the glued decoder, with label z. -/
structure Tag (r : Rim) (x : X 4) (z : X 3) : Prop where
  radius : rad x < r.B
  room : 0 < gap (s.H .outer) x
  label : L.read r x = L.index z

def ok (r : Rim) := {x | ∃ z, L.Tag r x z}

variable {x : X 4}

omit H in
lemma mapped (hx : L.Tag r x z) : L.map r x = X.cons (x 0) z := by
  simp only [map, hx.label, index, dir, stereo_unstereo, X.cons_tail]

omit H in
lemma map_time (r : Rim) (x) : L.map r x 0 = x 0 := X.cons_zero ..

lemma glue :
    EqOn (decode s.G .outer L.a) (decode s.G .future L.a ∘ r.back) over := by
  intro x hx
  have hb : x ∈ r.backSet := ⟨hx.2.trans H.Bgt.le, hx.1⟩
  have hy := H.maps_back hb
  have ho : r.back x ∈ over := (H.over _ hy.1).mpr ((H.ρ_back hb).le.trans hx.2)
  have he := L.cone.decode_cross L.line ho
  rwa [← (H.out_eq _ ho).eq_of_nhds, H.out_back' hb] at he

lemma read_outer (hm : rad x ≤ 1) : L.read r x = decode s.G .outer L.a x :=
  Rim.splice_old (L.glue H) hm

lemma read_future (hm : 0.5 ≤ rad x) : L.read r x = decode s.G .future L.a (r.back x) :=
  Rim.splice_new (L.glue H) hm

lemma map_outer (hm : rad x < 1) : L.map r =ᶠ[𝓝 x] L.chart .outer := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hm)] with y hy
  rw [map, L.read_outer H hy.le]
  rfl

lemma outerTag (ht : t ∈ L.span .outer z) : L.Tag r (L.path .outer z t) z := by
  obtain ⟨hb, hg⟩ := L.region ht
  exact ⟨lt_of_le_of_lt hb H.Bgt, hg, (L.read_outer H hb).trans (L.decoded ht (Or.inl rfl))⟩

lemma away (ht : t ∈ L.span .future z) (hm : L.path .future z t ∈ r.near) :
    Leg.future.Away (z 0) t := by
  right
  rintro rfl
  have he : L.path .future z (z 0) = L.src z := by
    simp [path, hit, ride, through, Leg.side, start, Sky.phase, vertex, Ray.event, src]
  rw [he] at hm
  exact lt_asymm (H.room _ hm) (L.cone.pass _ (L.src_mem z)).inside

lemma futureTag (ht : t ∈ L.span .future z) (hr : r.ρ (L.path .future z t) < r.B) :
    L.Tag r (r.out (L.path .future z t)) z := by
  have hb : L.path .future z t ∈ r.near := ⟨L.region ht, hr.le⟩
  have hy := (H.maps_out hb).2
  constructor
  · rwa [H.radius _ hb]
  · exact sub_pos.mpr (((H.bg.geometry.geo.horizon _).range _ trivial).2.trans_le
      ((show (0.26 : ℝ) ≤ 0.5 from by norm_num).trans hy))
  · rw [L.read_future H hy, H.back_out' hb, L.decoded ht (L.away H ht hb)]

lemma outer (hx : L.Tag r x z) (hm : rad x ≤ 1) :
    x 0 ∈ L.span .outer z ∧ L.path .outer z (x 0) = x := by
  have hs := L.cone.shot L.line (l := .outer) ⟨hm, hx.room⟩
  rw [sky, emit, ← L.read_outer H hm, hx.label] at hs
  exact hs.2

lemma inner (hx : L.Tag r x z) (hm : 0.5 ≤ rad x) :
    r.back x 0 ∈ L.span .future z ∧ L.path .future z (r.back x 0) = r.back x := by
  have hs := L.cone.shot L.line (l := .future) (H.maps_back ⟨hx.radius.le, hm⟩).1
  rw [sky, emit, ← L.read_future H hm, hx.label] at hs
  exact hs.2

/-! **A single clock**. In the glued region and before the seam (`rad > 1`),
we're on the inner leg. Here the exterior time is strictly increasing along the
ray; it reaches the birth time when the ray enters `rad ≤ 1`. From then on the
outer leg applies. Thus at fixed label:
* no two points have the same exterior time;
* entering the glued region with `rad > 1`, can run forward forever, with radius
  bounded by the entrance radius.
-/

lemma via (hx : L.Tag r x z) (hm : 1 < rad x) :
    ∃ t ∈ L.span .future z,
      L.path .future z t = r.back x ∧
      r.out (L.path .future z t) = x ∧
      L.clock r z t = x 0 ∧ r.ρ (L.path .future z t) = rad x ∧
      t < L.seam z := by
  have hb : x ∈ r.backSet := ⟨hx.radius.le, (show (0.5 : ℝ) ≤ 1 from by norm_num).trans hm.le⟩
  obtain ⟨ht, he⟩ := L.inner H hx hb.2
  have hr := (congrArg r.ρ he).trans (H.ρ_back hb)
  have hy := (congrArg r.out he).trans (H.out_back' hb)
  exact ⟨_, ht, he, hy, congrFun hy _, hr, L.before H ht (hr.symm ▸ hm)⟩

lemma no_birth (hx : L.Tag r x z) (hm : 1 < rad x) : x 0 < L.born z := by
  obtain ⟨t, ht, _, _, e, hr, hb⟩ := L.via H hx hm
  rw [← e, ← L.seam_clock H]
  exact L.clock_lt H ht (hr.le.trans hx.radius.le) (L.seam_span z) hb

lemma birth_iff (hx : L.Tag r x z) : L.born z ≤ x 0 ↔ rad x ≤ 1 :=
  ⟨fun h => le_of_not_gt (fun hm => (L.no_birth H hx hm).not_ge h),
    fun hm => (L.outer H hx hm).1⟩

lemma unique (hx : L.Tag r x z) {y} (hy : L.Tag r y z) (he : x 0 = y 0) : x = y := by
  have hr : rad x ≤ 1 ↔ rad y ≤ 1 := by rw [← L.birth_iff H hx, ← L.birth_iff H hy, he]
  by_cases hm : rad x ≤ 1
  · rw [← (L.outer H hx hm).2, he, (L.outer H hy (hr.mp hm)).2]
  obtain ⟨t, ht, _, hy₁, c₁, r₁, _⟩ := L.via H hx (not_le.mp hm)
  obtain ⟨u, hu, _, hy₂, c₂, r₂, _⟩ := L.via H hy (not_le.mp (hr.not.mp hm))
  rw [← c₁, ← c₂] at he
  rcases lt_trichotomy t u with h | rfl | h
  · exact ((L.clock_lt H ht (r₁.le.trans hx.radius.le) hu h).ne he).elim
  · exact hy₁.symm.trans hy₂
  · exact ((L.clock_lt H hu (r₂.le.trans hy.radius.le) ht h).ne he.symm).elim

lemma extend (hx : L.Tag r x z) (hm : 1 < rad x) (ht : x 0 ≤ t) :
    ∃ y, L.Tag r y z ∧ y 0 = t ∧ rad y ≤ rad x := by
  rcases le_total (L.born z) t with h | h
  · have hr := (L.region (l := .outer) (z := z) h).1
    exact ⟨_, L.outerTag H h, L.path_time .., le_trans hr hm.le⟩
  obtain ⟨u, hu, _, _, he, hr, hb⟩ := L.via H hx hm
  have hnear := hr.le.trans hx.radius.le
  have hc : ContinuousOn (L.clock r z) (Icc u (L.seam z)) := by
    intro v hv
    have hs := L.sub hu (L.seam_span z) hv
    exact (L.clock_d H hs (L.stays H hu hnear hs hv.1).2).1.continuousAt.continuousWithinAt
  obtain ⟨v, hv, hce⟩ := intermediate_value_Icc hb.le hc
    ⟨he.le.trans ht, h.trans (L.seam_clock H z).ge⟩
  have hs := L.sub hu (L.seam_span z) hv
  have hr' := (L.decreases_le H hu hnear hs hv.1).trans hr.le
  exact ⟨_, L.futureTag H hs (hr'.trans_lt hx.radius), hce,
    (H.radius _ (L.stays H hu hnear hs hv.1)).le.trans hr'⟩

lemma sphere (hr : rad x < r.B) (hg : 0 < gap (s.H .outer) x) :
    (L.read r x).2 ∈ shell 3 := by
  rcases le_or_gt (rad x) 1 with hm | hm
  · rw [L.read_outer H hm]; exact (L.cone.shot L.line (l := .outer) ⟨hm, hg⟩).1
  have hb : x ∈ r.backSet := ⟨hr.le, (show (0.5 : ℝ) ≤ 1 from by norm_num).trans hm.le⟩
  rw [L.read_future H hb.2]
  exact (L.cone.shot L.line (l := .future) (H.maps_back hb).1).1

/-! ### Local inversion -/

omit H in
lemma fixhead {f g : X 4 → X 4} (x : X 4)
    (he : ∀ᶠ y in 𝓝 x, f y = X.cons (y 0) (X.tail (g y)))
    (hg : CAt k g x) (hk : 1 ≤ k) :
    CAt k f x ∧ Rows f x = Rows g x := by
  let p : X 4 → X 4 := fun y => X.cons (y 0) (X.tail (g y))
  have h₀ : CAt k (fun y : X 4 => y 0) x :=
    (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ).contDiff.contDiffAt
  have ht : CAt k (fun y => X.tail (g y)) x :=
    hg.xtail
  have hp : CAt k p x :=
    h₀.xcons ht
  have q : f =ᶠ[𝓝 x] p := he
  refine ⟨hp.congr q, ?_⟩
  funext v
  unfold Rows
  rw [q.fderiv_eq, Function.comp_apply, X.fderiv_cons (h₀.diff hk) (ht.diff hk),
    X.tail_cons, X.fderiv_tail (hg.diff hk)]
  rfl

lemma regular (hx : L.Tag r x z) :
    CAt k (L.read r) x ∧ CAt k (L.map r) x ∧
    Optical (tensor (r.metric s.toCoreModel) x) (Rows (L.map r) x) := by
  have dec {l : Leg} {u : ℝ} (ht : u ∈ L.span l z) (hn : l.Away (z 0) u) :
      CAt k (decode s.G l L.a) (L.path l z u) :=
    L.cone.reg_decode L.line (L.unit z) ht hn ((L.axis.reg _).lower le_top) L.reg
  -- Either chart suffices in overlap. Future chart: composition with
  -- the transition, then reset the first coordinate to exterior time.
  rcases lt_or_ge (rad x) 1 with hm | hm
  · obtain ⟨ht, e⟩ := L.outer H hx hm.le
    have hn : Leg.outer.Away (z 0) (x 0) := Or.inl rfl
    constructor
    · have h := dec ht hn
      rw [e] at h
      apply h.congr
      filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hm)] with y hy
      exact L.read_outer H hy.le
    have hp := (L.patch ht hn).2.1
    rw [e] at hp
    have he := L.map_outer H hm
    refine ⟨hp.congr he, ?_⟩
    unfold Rows tensor
    rw [he.fderiv_eq, H.g_old hm.le, ← e]
    exact L.optical ht hn
  have hlt := (show (0.5 : ℝ) < 1 from by norm_num).trans_le hm
  have hb : x ∈ r.backSet := ⟨hx.radius.le, hlt.le⟩
  have hc := (H.reg_back _ hb).lower (show k ≤ ⊤ from le_top)
  obtain ⟨ht, e⟩ := L.inner H hx hb.2
  have hn := L.away H ht (e.symm ▸ H.maps_back hb)
  constructor
  · have h := dec ht hn
    rw [e] at h
    apply (h.chain hc).congr
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    exact L.read_future H hy.le
  have hp := (L.patch ht hn).2.1
  have ho := L.optical ht hn
  rw [e] at hp ho
  obtain ⟨hf, he⟩ := fixhead (f := L.map r) (g := L.chart Leg.future ∘ r.back) x (by
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    rw [map, L.read_future H hy.le, chart, Function.comp_apply, coord, X.tail_cons]; rfl)
    (hp.chain hc) L.one
  refine ⟨hf, ?_⟩
  rw [he, H.g_tensor hb]
  have hr : Rows (L.chart Leg.future ∘ r.back) x =
      Rows (L.chart Leg.future) (r.back x) ∘ (jac r.back x).mv := by
    funext v
    simp [Rows, fderiv_comp x (hp.diff L.one) (hc.diff L.one), jac_mv]
  rw [hr]
  exact ho.pull (H.det_back hb)

lemma opened : IsOpen (L.ok r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨z, hx⟩
  have hc := (L.regular H hx).1.continuousAt
  have hm : (L.read r x).2 ≠ stereoPole L.b := by
    rw [hx.label]
    exact (unstereo_mem L.b (X.tail z)).2
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx.radius),
    (gap_cont H.toStationGood hx.room).eventually (lt_mem_nhds hx.room),
    hc.snd.eventually (eventually_ne_nhds hm)] with y hr hg hn
  refine ⟨X.cons (L.read r y).1 (stereo L.b (L.read r y).2), hr, hg, ?_⟩
  rw [index, dir, X.tail_cons, X.cons_zero, unstereo_stereo ⟨L.sphere H hr hg, hn⟩]

omit H in
lemma ok_tag (hx : x ∈ L.ok r) : L.Tag r x (X.tail (L.map r x)) := by
  obtain ⟨z, hz⟩ := hx
  rwa [L.mapped hz, X.tail_cons]

lemma tendsto (hx : L.Tag r x z) : Tendsto (fun y => X.tail (L.map r y)) (𝓝 x) (𝓝 z) := by
  simpa only [ContinuousAt, L.mapped hx, X.tail_cons] using
    (L.regular H hx).2.1.continuousAt.xtail

open Classical in
def project (r : Rim) (y : X 4) :=
  if h : y ∈ L.map r '' L.ok r then h.choose else y

lemma left : LeftInvOn (L.project r) (L.map r) (L.ok r) := by
  intro x hx
  have h := mem_image_of_mem (L.map r) hx
  rw [project, dite_eq_left h]
  obtain ⟨hy, he⟩ := h.choose_spec
  have ht := L.ok_tag hy
  rw [he] at ht
  exact L.unique H ht (L.ok_tag hx)
    (by simpa [L.map_time] using congrFun he 0)

omit H in
lemma project_time (r : Rim) (y) : L.project r y 0 = y 0 := by
  unfold project
  split
  · rename_i h
    simpa [L.map_time] using congrFun h.choose_spec.2 0
  · rfl

lemma left_local (hx : L.Tag r x z) :
    L.project r ∘ L.map r =ᶠ[𝓝 x] id :=
  eventually_of_mem ((L.opened H).mem_nhds ⟨_, hx⟩) (L.left H)

lemma invert (hx : x ∈ L.ok r) :
    CAt k (L.project r) (L.map r x) ∧
    ∀ᶠ y in 𝓝 (L.map r x), L.project r y ∈ L.ok r ∧ L.map r (L.project r y) = y := by
  have ht := L.ok_tag hx
  obtain ⟨_, hr, ho⟩ := L.regular H ht
  have hd := hr.diff L.one
  have hi := ho.inj (H.g_temporal ht.radius.le) hd (L.map_time r)
  obtain ⟨hm, reg, -⟩ := hr.inverse_facts L.one hi
  refine ⟨reg _ (L.left_local H ht), ?_⟩
  rw [← hm, eventually_map]
  filter_upwards [(L.opened H).mem_nhds hx] with y hy
  rw [L.left H hy]
  exact ⟨hy, rfl⟩

lemma inward (hx : L.Tag r x z) (hm : 1 < rad x) :
    pd 0 (rad ∘ L.project r) (L.map r x) < 0 := by
  obtain ⟨_, hr, ho⟩ := L.regular H hx
  have hx' : x ∈ L.ok r := ⟨_, hx⟩
  have ht := H.g_temporal hx.radius.le
  let v := pd 0 (L.project r) (L.map r x)
  have hd := (L.invert H hx').1.diff L.one
  have ev : v 0 = 1 := (fd_time hd (L.project_time r) _).trans (by simp)
  have hk : Rows (L.map r) x v = 0 := by
    have he : L.map r ∘ L.project r =ᶠ[𝓝 (L.map r x)] id :=
      (L.invert H hx').2.mono fun _ h => h.2
    have hi := fd_inv hd (hr.diff L.one) (L.left H hx') he
    unfold v pd
    rw [Rows, Function.comp_apply, hi]
    ext; simp [X.tail_apply]
  have hv := ht.isTime_iff.mp (H.g_radial
    ⟨hx.radius.le, (show (0.5 : ℝ) ≤ 1 from by norm_num).trans hm.le⟩)
    v ⟨ho.causal v hk, by simp [dtCov, ev]⟩ (fun e => by simp [e] at ev)
  rw [neg_dotProduct, dotGrad, neg_pos] at hv
  have hr' : DifferentiableAt ℝ rad (L.project r (L.map r x)) := by
    rw [L.left H hx']
    exact (rad_cAt (zero_lt_one.trans hm)).diff le_rfl
  rwa [pd, fderiv_comp _ hr' hd, L.left H hx', ContinuousLinearMap.comp_apply]

/-! ### Separation across vertex echoes -/

def OnRay (s : Station c) (l : Leg) (e : X 4) (d : X 3) (x : X 4) :=
  x 0 ∈ l.times s.G (e 0) (Sky.phase (s.G .inner) e d) ∧
  Ray.event (x 0) (through s.G l.side (e 0) (x 0) (Sky.phase (s.G .inner) e d)) = x

lemma outer_ray (hx : L.Tag r x z) (hm : rad x ≤ 1) :
    OnRay s .outer (L.src z) (L.dir z) x := by
  rw [OnRay, src, vertex, X.cons_zero]
  exact L.outer H hx hm

lemma inner_ray (hx : L.Tag r x z) (hm : 0.5 ≤ rad x) :
    OnRay s .future (L.src z) (L.dir z) (r.back x) := by
  rw [OnRay, src, vertex, X.cons_zero]
  exact L.inner H hx hm

lemma back_echo (m : ℤ) (x : X 4) :
    r.back (echo .outer (m * s.L) x) = echo .inner (m * s.L) (r.back x) := by
  have p : Function.Periodic (fun a =>
      echo .inner (-a) (r.back (echo .outer a x))) s.L := by
    intro a
    dsimp only
    rw [add_comm, echo_add .outer, H.echo_back, ← echo_add, neg_add_rev,
      add_assoc, neg_add_cancel, add_zero]
  have e := p.zsmul m 0
  apply_fun (echo .inner (m * s.L)) at e
  simpa [← echo_add, zsmul_eq_mul] using e

lemma echo_ray (m : ℤ) (hx : OnRay s l (L.src z) (L.dir z) x) :
    OnRay s l (echo .inner (m * s.L) (L.src z)) (L.dir z) (echo l.side (m * s.L) x) := by
  let a := fun _ : ℝ => L.a (z 0)
  have ha : IsLine 1 s.G R a := L.cone.vertical _ (L.line.bound _) _
  rw [OnRay, src, vertex, X.cons_zero] at hx
  change x 0 ∈ times s.G l a (z 0) (L.dir z) ∧
    hit s.G l a (z 0) (L.dir z) (x 0) = x at hx
  have e := L.cone.hit_echo ha (fun _ => rfl)
    (fun i => (H.bg.geometry.geo.periodic i).int_mul m) (L.unit z) hx.1
  have hs : echo .inner (m * s.L) (L.src z) = vertex a (z 0 + m * s.L) := by
    simp [src, vertex, echo, ← X.cons_add, a]
  have ht : echo l.side (m * s.L) x 0 =
      if l = Leg.outer then x 0 - m * s.L else x 0 + m * s.L := by
    cases l <;> simp [Leg.side, echo, sub_eq_add_neg]
  dsimp only at e
  rw [hx.2] at e
  rw [hs, OnRay, ht, vertex, X.cons_zero]
  exact e

omit H in
lemma forbid {u v : X 4} {d d' : X 3} (hc : ConeTube s.G s.H R)
    (hu : u ∈ tube R) (hv : v ∈ tube R)
    (hd : d ∈ shell 3) (hd' : d' ∈ shell 3)
    (hx : OnRay s l u d x) (hy : OnRay s l v d' x) :
    ¬ Ch (s.G .inner) u v := by
  intro he
  apply hc.separate hu hv he hd hd' hx.1 hy.1
  simpa [Ray.event] using congrArg X.tail (hx.2.trans hy.2.symm)

lemma separate {M : Line s R k} {w : X 3} (m : ℤ)
    (hx : L.Tag r x z)
    (hy : M.Tag r (echo .outer (m * s.L) x) w) :
    ¬ Ch (s.G .inner) (echo .inner (m * s.L) (L.src z)) (M.src w) ∧
    ¬ Ch (s.G .inner) (M.src w) (echo .inner (m * s.L) (L.src z)) := by
  have hu : echo .inner (m * s.L) (L.src z) ∈ tube R := by
    rw [tube_mem, rad_echo]; exact L.src_mem z
  obtain ⟨l, u, h1, h2⟩ : ∃ l u,
      OnRay s l (echo .inner (m * s.L) (L.src z)) (L.dir z) u ∧
      OnRay s l (M.src w) (M.dir w) u := by
    rcases le_or_gt (rad x) 1 with h | h
    · exact ⟨.outer, _, L.echo_ray H m (L.outer_ray H hx h), M.outer_ray H hy (by rwa [rad_echo])⟩
    · have h' : 0.5 ≤ rad x := by linarith only [h]
      have b := M.inner_ray H hy (by rwa [rad_echo])
      rw [back_echo H] at b
      exact ⟨.future, _, L.echo_ray H m (L.inner_ray H hx h'), b⟩
  exact ⟨forbid L.cone hu (M.src_mem w) (L.unit z) (M.unit w) h1 h2,
    forbid L.cone (M.src_mem w) hu (M.unit w) (L.unit z) h2 h1⟩

lemma late (hx : L.Tag r x z) (ht : L.born z < x 0) :
    L.map r =ᶠ[𝓝 x] L.chart .outer ∧
    L.project r =ᶠ[𝓝 (L.map r x)] L.shoot .outer := by
  obtain ⟨hs, e⟩ := L.outer H hx ((L.birth_iff H hx).mp ht.le)
  have hm : rad x < 1 := by
    apply lt_of_le_of_ne ((L.birth_iff H hx).mp ht.le)
    intro he
    apply ht.ne'
    apply ((L.exits z).birth_iff L.low ht.le).mp
    have : rad (L.path .outer z (x 0)) = 1 := by rwa [e]
    simp only [rad, path, hit, Ray.event, X.tail_cons] at this
    exact this
  have h := L.map_outer H hm
  refine ⟨h, ?_⟩
  obtain ⟨hp, hin⟩ := L.invert H (show x ∈ L.ok r from ⟨_, hx⟩)
  have hc : Tendsto (L.project r) (𝓝 (L.map r x)) (𝓝 x) := by
    simpa only [ContinuousAt, L.left H ⟨_, hx⟩] using hp.continuousAt
  have he := (L.patch hs (Or.inl rfl)).2.2.2
  rw [e] at he
  filter_upwards [hc.eventually h, hc.eventually he, hin] with y hy he' hmy
  rw [Function.comp_apply, ← hy, hmy.2] at he'
  exact he'.symm

omit H in
lemma src_cont : Continuous L.src :=
  (continuous_apply 0).xcons <|
    (continuous_iff_continuousAt.mpr (fun u => (L.axis.reg u).continuousAt)).comp
      (continuous_apply 0 : Continuous (fun y : X 3 => y 0))

omit H in
lemma dir_cont : Continuous L.dir :=
  (continuous_unstereo _).comp X.continuous_tail

omit H in
lemma fire_cont : Continuous L.fire := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hv : L.src z ∈ tube 1 :=
    ((L.exits z).start.trans (by norm_num : (0.5 : ℝ) < 1)).le
  exact (Sky.phase_reg (L.reg.good .inner _ hv) (L.dir z)).continuousAt.comp
    (f := fun x => (L.src x, L.dir x))
    ((L.src_cont.prodMk L.dir_cont).continuousAt (x := z))

omit H in
lemma born_cont : Continuous L.born :=
  continuous_iff_continuousAt.mpr fun z =>
    ((L.exits z).reg_birth L.low).continuousAt.comp (f := fun x : X 3 => (x 0, L.fire x))
      (((continuous_apply 0).prodMk L.fire_cont).continuousAt (x := z))

end Line

/-! ### Launch box -/

namespace Line

lemma ball_eq (z : X 3) {δ : ℝ} (hδ : 0 < δ) :
    Metric.closedBall z δ = Icc (fun i => z i - δ) (fun i => z i + δ) := by
  ext y
  rw [Metric.mem_closedBall, dist_pi_le_iff hδ.le]
  simp_rw [← Metric.mem_closedBall, Real.closedBall_eq_Icc, mem_Icc, forall_and]
  rfl

/-- A start box around a center label. The whole forward pipe is then covered. -/
structure Launch (L : Line s R k) (r : Rim) (o : X 3) where
  atlas : r.Atlas s
  t : ℝ
  δ : ℝ
  pos : 0 < δ
  start : ∀ z ∈ Icc (fun i => o i - δ) (fun i => o i + δ), ∃ x, L.Tag r x z ∧ x 0 = t ∧
    rad x ∈ Ioo (r.R + 0.5 * r.d) (r.R + 0.75 * r.d)

namespace Launch

variable {L : Line s R k} {r : Rim} {o : X 3} (h : L.Launch r o)
variable {x y : X 4}

def pipe : Pipe :=
  ⟨h.t, fun i => o i - h.δ, fun i => o i + h.δ, L.project r, L.map r⟩

lemma compact : IsCompact h.pipe.labels := isCompact_Icc

lemma center : o ∈ interior h.pipe.labels := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  change Icc (fun i => o i - h.δ) (fun i => o i + h.δ) ∈ 𝓝 o
  rw [← ball_eq _ h.pos]
  exact Metric.closedBall_mem_nhds _ h.pos

def early (C : ℝ) := {y ∈ h.pipe.box | y 0 ≤ C}

lemma compact_early (C : ℝ) : IsCompact (h.early C) := by
  have e : h.early C =
      (X.consEquiv 3).symm ⁻¹' (Icc h.t C ×ˢ h.pipe.labels) := by
    ext x; exact ⟨fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩, fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩⟩
  rw [e]
  exact (X.consEquiv 3).symm.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod h.compact)

lemma projects (hy : y ∈ h.pipe.box) :
    L.Tag r (L.project r y) (X.tail y) ∧
      rad (L.project r y) ≤ r.R + 0.75 * r.d ∧
      (y 0 = h.t → r.R + 0.5 * r.d < rad (L.project r y)) := by
  obtain ⟨z, hz, e, hl, hw⟩ := h.start _ hy.2
  have h1 : 1 < rad z := lt_trans (by linarith only [h.atlas.width, h.atlas.one]) hl
  obtain ⟨x, hx, e', hr⟩ := L.extend h.atlas hz h1 (e.le.trans hy.1)
  have hm : L.map r x = y := by rw [L.mapped hx, e', X.cons_tail]
  rw [show L.project r y = x from by rw [← hm, L.left h.atlas ⟨_, hx⟩]]
  refine ⟨hx, hr.trans hw.le, fun ht => ?_⟩
  rwa [L.unique h.atlas hx hz (by rw [e', ht, e])]

lemma map_project (hy : y ∈ h.pipe.box) : L.map r (L.project r y) = y := by
  rw [L.mapped (h.projects hy).1, L.project_time, X.cons_tail]

lemma tag (hx : x ∈ h.pipe.image) : ∃ z ∈ h.pipe.labels, L.Tag r x z := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, hy.2, (h.projects hy).1⟩

lemma reg : COn k (L.project r) h.pipe.box := by
  intro y hy
  rw [← h.map_project hy]
  exact (L.invert h.atlas ⟨_, (h.projects hy).1⟩).1

lemma age : ∃ C, ∀ y ∈ h.pipe.box, 1 < rad (L.project r y) → y 0 ≤ C := by
  obtain ⟨C, hC⟩ := h.compact.bddAbove_image L.born_cont.continuousOn
  refine ⟨C, fun y hy hm => ?_⟩
  have hn := L.no_birth h.atlas (h.projects hy).1 hm
  rw [L.project_time] at hn
  exact hn.le.trans (hC (mem_image_of_mem _ hy.2))

lemma inward : ∃ δ > 0, ∀ y ∈ h.pipe.box, r.R - r.d ≤ rad (L.project r y) →
    pd 0 (rad ∘ L.project r) y ≤ -δ := by
  obtain ⟨C, hC⟩ := h.age
  have hb : 1 < r.R - r.d := by linarith only [h.atlas.width, h.atlas.lo]
  let A := h.early C ∩ (rad ∘ L.project r) ⁻¹' Ici (r.R - r.d)
  have hc := h.compact_early C
  have ha : IsCompact A := hc.of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed
      (continuous_rad.comp_continuousOn
        (fun _ hy => (h.reg _ hy.1).continuousAt.continuousWithinAt)) hc.isClosed isClosed_Ici)
    inter_subset_left
  have hp : ContinuousOn (pd 0 (rad ∘ L.project r)) A := by
    intro y hy
    have hpos : 0 < rad (L.project r y) := zero_lt_one.trans (hb.trans_le hy.2)
    have hk : CAt k (rad ∘ L.project r) y := (rad_cAt hpos).chain (h.reg _ hy.1.1)
    exact (hk.pd 0 (l := 0) (by simpa using L.one)).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hδ'⟩ := ha.exists_forall_le' hp.neg (a := 0) (fun y hy =>
    neg_pos.mpr (by
      have hn := L.inward h.atlas (h.projects hy.1.1).1 (hb.trans_le hy.2)
      rwa [h.map_project hy.1.1] at hn))
  refine ⟨_, hδ, fun y hy hm => ?_⟩
  have := hδ' y ⟨⟨hy, hC y hy (hb.trans_le hm)⟩, hm⟩
  simpa using neg_le_neg this

lemma above {z : X 3} (hx : L.Tag r x z) (hz : z ∈ h.pipe.labels)
    (hr : rad x ≤ r.R + 0.5 * r.d) (hm : 1 < rad x) : h.t < x 0 := by
  obtain ⟨y, hy, e, hlt, _⟩ := h.start z hz
  by_contra! hn
  obtain ⟨w, hw, he, hle⟩ := L.extend h.atlas hx hm hn
  exact hlt.not_ge ((L.unique h.atlas hw hy (he.trans e.symm)) ▸ hle.trans hr)

/-- Coverage of the inner part of the collar. -/
lemma enters {z : X 3} (hx : L.Tag r x z) (hz : z ∈ interior h.pipe.labels)
    (hr : rad x ≤ r.R + 0.5 * r.d) (hm : 1 < rad x) :
    x ∈ interior h.pipe.image := by
  have ht := h.above hx (interior_subset hz) hr hm
  have hd := L.tendsto h.atlas hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht),
    hd.eventually (mem_interior_iff_mem_nhds.mp hz), L.left_local h.atlas hx] with y h1 h2 h3
  exact ⟨L.map r y, ⟨by rw [L.map_time]; exact h1.le, h2⟩, h3⟩

lemma margin (hx : L.Tag r x o) : h.pipe.margin x h.δ := by
  intro i
  simp [Pipe.lo, Pipe.lab, pipe, L.mapped hx]

lemma good {n : ℕ} (hn : ↑n ≤ k) : h.pipe.Good n r (r.metric s.toCoreModel) where
  width i := by
    simp only [Pipe.lo, pipe, X.cons_succ]
    exact (sub_lt_self _ h.pos).trans (lt_add_of_pos_right _ h.pos)
  time := L.project_time r
  reg := h.reg.lower hn
  reg' _ hx := by
    obtain ⟨_, _, hx⟩ := h.tag hx
    exact (L.regular h.atlas hx).2.1.lower hn
  left _ hy := by
    have he := (L.invert h.atlas ⟨_, (h.projects hy).1⟩).2
    rw [h.map_project hy] at he
    exact he.mono fun _ h => h.2
  right _ hx := by
    obtain ⟨_, _, hx⟩ := h.tag hx
    exact L.left_local h.atlas hx
  null _ hx := by
    obtain ⟨_, _, hx⟩ := h.tag hx
    filter_upwards [(L.opened h.atlas).mem_nhds ⟨_, hx⟩] with y hy i
    obtain ⟨_, hy⟩ := hy
    obtain ⟨-, hr, o⟩ := L.regular h.atlas hy
    exact o.null (h.atlas.g_temporal hy.radius.le) (hr.diff L.one) i
  start := by
    rintro _ ⟨y, hy, rfl⟩ e
    apply (h.projects hy).2.2
    simpa only [Pipe.lo, pipe, L.project_time, X.cons_zero] using e
  radius := by
    rintro _ ⟨y, hy, rfl⟩
    exact (h.projects hy).2.1
  age := by
    obtain ⟨C, hC⟩ := h.age
    refine ⟨C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hr
    have hb : 1 < r.R - r.d := by linarith only [h.atlas.width, h.atlas.lo]
    exact (L.project_time r y).le.trans (hC _ hy (hb.trans_le hr))
  inward := h.inward

end Launch

variable (L : Line s R k) {r : Rim} (H : r.Atlas s)
include H

lemma begin (z : X 3) :
    ∃ x, L.Tag r x z ∧ rad x ∈ Ioo (r.R + 0.5 * r.d) (r.R + 0.75 * r.d) := by
  have hm := L.seam_span z
  have hi : r.ρ (L.path .future z (L.seam z)) ≤ 1 :=
    (H.over _ (L.region hm)).mp ⟨(L.seam_rad z).ge, L.region hm⟩
  have hz : z 0 ∈ L.span .future z := ⟨le_rfl, hm.1.trans hm.2⟩
  have hb : r.B < r.ρ (L.path .future z (z 0)) := by
    by_contra! hn
    exact (L.away H hz ⟨L.region hz, hn⟩).elim (by simp) (· rfl)
  let a := r.R + 0.6 * r.d
  have h1 : 1 < a := by unfold a; linarith only [H.width, H.one]
  have h2 : a < r.B := by unfold a Rim.B; linarith only [H.width]
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hm.1
    (fun _ h => (L.rho_d H (L.sub hz hm h)).continuousAt.continuousWithinAt)
    ⟨hi.trans h1.le, (h2.trans hb).le⟩
  change r.ρ (L.path .future z t) = a at e
  have hs := L.sub hz hm ht
  rw [← e] at h2
  refine ⟨_, L.futureTag H hs h2, ?_⟩
  rw [H.radius _ ⟨L.region hs, h2.le⟩, e]
  unfold a; constructor <;> linarith only [H.width]

lemma launch {z : X 3} {A : Set (X 3)} (ha : A ∈ 𝓝 z) :
    ∃ h : L.Launch r z, h.pipe.labels ⊆ A := by
  obtain ⟨x, hx, hb⟩ := L.begin H z
  have h0 : x ∈ L.ok r := ⟨_, hx⟩
  have hd : Tendsto (X.cons (x 0)) (𝓝 z) (𝓝 (L.map r x)) := by
    rw [L.mapped hx]
    exact tendsto_const_nhds.xcons tendsto_id
  have he : ∀ᶠ z' in 𝓝 z, z' ∈ A ∧
      ∃ y, L.Tag r y z' ∧ y 0 = x 0 ∧ rad y ∈ Ioo (r.R + 0.5 * r.d) (r.R + 0.75 * r.d) := by
    obtain ⟨hr, hi⟩ := L.invert H h0
    have hg := continuous_rad.continuousAt.comp hr.continuousAt
    filter_upwards [ha, hd.eventually hi, hd.eventually (hg.eventually
      (isOpen_Ioo.mem_nhds (by simpa only [Function.comp_apply, L.left H h0] using hb)))]
      with z' ha' h1 h2
    have ht := L.ok_tag h1.1
    rw [h1.2, X.tail_cons] at ht
    exact ⟨ha', _, ht, by rw [L.project_time, X.cons_zero], h2⟩
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  rw [ball_eq _ hδ] at h
  exact ⟨⟨H, x 0, δ, hδ, fun _ hy => (h hy).2⟩, fun _ hy => (h hy).1⟩

end Line

/-! ### Growth on a truncated launch box -/

open Robust.Train

variable {ε D : ℝ}

lemma exp_pay (A t p : ℝ) (h : p * D < ε) :
    ∀ᶠ x in atTop, A * Real.exp (p * (t + D * Real.log x)) < x ^ ε := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
    (eventually_gt_atTop (A * Real.exp (p * t))), eventually_gt_atTop (0 : ℝ)] with x hx h0
  rw [Real.rpow_sub h0, lt_div_iff₀ (by positivity)] at hx
  rwa [show p * (t + D * Real.log x) = p * t + Real.log x * (p * D) by ring,
    Real.exp_add, ← Real.rpow_def_of_pos h0, ← mul_assoc]

lemma time_pay (h : 0 < ε) (t D : ℝ) :
    ∀ᶠ x in atTop, t + D * Real.log x ≤ x ^ ε := by
  have ho := (isLittleO_log_rpow_atTop h).const_mul_left D
  filter_upwards [ho.bound (show 0 < (1 : ℝ)/2 by norm_num),
    (tendsto_rpow_atTop h).eventually (eventually_gt_atTop (2 * t)), eventually_gt_atTop 0]
    with x hx h1 h0
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 _)] at hx
  linarith only [(abs_le.mp hx).2, h1]

lemma compact_pay {A F : Type} [TopologicalSpace A] [SeminormedAddCommGroup F]
    {Z : Set A} {f : A → F} (hc : IsCompact Z) (hf : ContinuousOn f Z) (h : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ∈ Z, ‖f y‖ ≤ x ^ ε := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  filter_upwards [(tendsto_rpow_atTop h).eventually (eventually_ge_atTop C)]
    with _ hx _ hy using (hC _ hy).trans hx

lemma jets_pay {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Set (X 4)} {f : X 4 → F}
    (hc : IsCompact Z) (hf : COn n f Z) (h : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ∈ Z, Jets n f y (x ^ ε) := by
  have he : ∀ᶠ x in atTop, ∀ w ∈ {w : List (Fin 4) | w.length ≤ n},
      ∀ y ∈ Z, ‖pds w f y‖ ≤ x ^ ε := by
    apply (eventually_all_finite (List.finite_length_le ..)).mpr
    intro w hw
    apply compact_pay hc _ h
    have h0 : 0 + (w.length : ℕ∞) ≤ n := by rw [zero_add]; exact_mod_cast (show _ ≤ n from hw)
    exact fun y hy => ((hf y hy).pds w h0).continuousAt.continuousWithinAt
  filter_upwards [he] with x hx y hy using ⟨hf y hy, fun w hw => hx w hw y hy⟩

variable {n : ℕ} {L : Line s R k} {r : Rim} {o : X 3}

lemma early_pay (h : L.Launch r o) (hn : ↑n ≤ k) (he : 0 < ε) (u : ℝ) :
    ∀ᶠ f : ℝ in atTop, ∀ y ∈ h.early u,
      let x := L.project r y
      Jets n (L.project r) y (f ^ ε) ∧ Jets n (L.map r) x (f ^ ε) ∧
      (f ^ ε)⁻¹ < gap (s.H .outer) x := by
  let S := h.early u
  have cs := h.compact_early u
  have hr : COn n (L.project r) S := fun y hy => (h.reg _ hy.1).lower hn
  let I := L.project r '' S
  have ci : IsCompact I := cs.image_of_continuousOn
    (fun y hy => (hr y hy).continuousAt.continuousWithinAt)
  have hi : I ⊆ L.ok r := by rintro _ ⟨_, hy, rfl⟩; exact ⟨_, (h.projects hy.1).1⟩
  have hs : COn n (L.map r) I := fun x hx =>
    (L.regular h.atlas (L.ok_tag (hi hx))).2.1.lower hn
  have hp := fun x (hx : x ∈ I) => (L.ok_tag (hi hx)).room
  obtain ⟨d, hd, hg⟩ := ci.exists_forall_le'
    (fun x hx => (gap_cont h.atlas.toStationGood (hp x hx)).continuousWithinAt) hp
  filter_upwards [jets_pay cs hr he, jets_pay ci hs he,
    ((tendsto_rpow_atTop he).inv_tendsto_atTop).eventually (gt_mem_nhds hd)]
    with _ cs ci hf y hy
  exact ⟨cs y hy, ci _ (mem_image_of_mem _ hy),
    hf.trans_le (hg _ (mem_image_of_mem _ hy))⟩

lemma short (h : L.Launch r o) {T A : ℝ} (ht : T ≤ A)
    (pay : ∀ y ∈ h.early (h.t + T),
      let x := L.project r y
      Jets n (L.project r) y A ∧ Jets n (L.map r) x A ∧ A⁻¹ < gap (s.H .outer) x) :
    Short n (h.pipe.cut T) A (s.H .outer) := by
  have sub : (h.pipe.cut T).box ⊆ h.early (h.t + T) := by
    intro y hy
    obtain ⟨a, b⟩ := Pipe.cut_box.mp hy
    exact ⟨a, by simpa [Pipe.lo, Line.Launch.pipe] using b⟩
  refine ⟨by simpa [Pipe.cut], fun _ hy => (pay _ (sub hy)).1, ?_, ?_⟩
  · rintro _ ⟨_, hy, rfl⟩
    exact (pay _ (sub hy)).2.1
  · rintro _ ⟨_, hy, rfl⟩
    exact (pay _ (sub hy)).2.2

theorem growth (n : ℕ) (hn : 1 ≤ n) (he : 0 < ε) (hd : 0 < D) :
    ∃ r₀ : ℕ, ∀ {c : Source.Config}, r₀ ≤ c.r →
      ∀ {s : Station c} {R} {L : Line s R (n + 1)} {r : Rim} {o : X 3} (h : L.Launch r o),
        ∀ᶠ f : ℝ in atTop, Short n (h.pipe.cut (D * Real.log f)) (f ^ ε) (s.H .outer) := by
  obtain ⟨P, hp, hb⟩ := exterior_bounds n hn
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (0.02 * (P + 1) * D / ε + 1)
  refine ⟨r₀, ?_⟩
  intro c hc s R L r o h
  let p := 0.02 * s.v.κ
  have hg := h.atlas.bg.geometry.geo
  have hκ : 0 < s.v.κ := hg.rates.pos
  have hp' : 0 < p := mul_pos (by norm_num) hκ
  have hsmall : (P + 1) * p * D < ε := by
    have hc' := hr₀.trans_le (show (r₀:ℝ) ≤ c.r by exact_mod_cast hc)
    have hv : |1/2 + 1/s.v.κ - (c.r + 1/2)| < (1 : ℝ)/10 := h.atlas.bg.geometry.rates
    have hq : 0.02 * (P + 1) * D / ε < 1/s.v.κ := by
      linarith only [hc', (abs_lt.mp hv).1]
    rw [div_lt_div_iff₀ he hκ, one_mul] at hq
    rw [show (P + 1) * p * D = 0.02 * (P + 1) * D * s.v.κ by unfold p; ring]; exact hq
  have h₁ : p * D < ε := lt_trans
    (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left hp' (by linarith only [hp])) hd) hsmall
  have h₂ : P * p * D < ε :=
    lt_trans (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (lt_add_one P) hp') hd) hsmall
  obtain ⟨B, hB⟩ := h.compact.bddAbove_image L.born_cont.continuousOn
  obtain ⟨M, hM⟩ := h.compact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C, hC, hb⟩ := hb _ _ _ L.a _ p M L.cone
    (L.reg.of_le (by norm_cast))
    ⟨fun _ => (L.axis.reg _).lower le_top, L.axis.bound, L.axis.time⟩ hp' hg.extFreq
  have ha : (n : ℕ∞) ≤ n + 1 := le_self_add
  have high (a : ℝ) := (tendsto_rpow_atTop he).eventually (eventually_ge_atTop a)
  -- Pay exponential costs at maximum age; the choice of roughness left slack for constants.
  filter_upwards [early_pay h ha he (max 0 B), exp_pay C h.t _ h₁, exp_pay C h.t _ h₂,
    time_pay he h.t D, time_pay he 0 D, high 1, high M] with
    f early exp₁ exp₂ htime htime' hi hmf
  refine short h (by simpa using htime') ?_
  intro y hy
  dsimp only
  rcases le_or_gt (y 0) (max 0 B) with hs | hs
  · exact early _ ⟨hy.1, hs⟩
  -- Late times: past the birth time for its label, so now just use exterior_bounds.
  have hx := (h.projects hy.1).1
  have hu := L.project_time r y
  have ht : L.born (X.tail y) < y 0 :=
    (hB (mem_image_of_mem _ hy.1.2)).trans_lt (max_lt_iff.mp hs).2
  have hrad := (L.birth_iff h.atlas hx).mp (hu.symm ▸ ht.le)
  obtain ⟨hm, he⟩ := L.late h.atlas hx (by rwa [hu])
  have eq := h.map_project hy.1
  rw [eq] at he
  have hyn := hM _ hy.1.2
  obtain ⟨hr, hj⟩ := hb L.b y hyn ht.le
  have eq' : param s.G .outer L.a L.b y = _ := he.eq_of_nhds.symm
  rw [eq'] at hr hj
  have pay {a : ℝ} (ha : 0 ≤ a) :
      C * Real.exp (a * y 0) ≤ C * Real.exp (a * (h.t + D * Real.log f)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 ha)) hC.le
  have e₁ := (pay hp'.le).trans_lt exp₁
  have e₂ := (pay (mul_nonneg hp.le hp'.le)).trans exp₂.le
  have ht' : ‖y 0‖ ≤ f ^ ε := by
    rw [Real.norm_eq_abs, abs_of_pos (max_lt_iff.mp hs).1]
    exact hy.2.trans htime
  have bound (u : X 4) (eq : u 0 = y 0) (hb : ‖X.tail u‖ ≤ f ^ ε) : ‖u‖ ≤ f ^ ε := by
    rw [← X.cons_tail u, X.norm_cons, eq]; exact max_le ht' hb
  refine ⟨⟨(h.reg _ hy.1).lower ha, ?_⟩,
    ⟨(L.regular h.atlas hx).2.1.lower ha, ?_⟩, ?_⟩
  -- Order zero includes time, not covered by exterior_bounds: direct logarithmic cost.
  · rintro (_|w) hw
    · exact bound _ hu ((norm_le_len _).trans (hrad.trans hi))
    rw [pds_congr _ he]
    exact (hj _ (by simp) hw).1.trans e₂
  · rintro (_|w) hw
    · rw [pds_nil, eq]; exact bound _ rfl (hyn.trans hmf)
    rw [pds_congr _ hm]
    exact (hj _ (by simp) hw).2.trans e₂
  · rw [← one_div]
    apply (one_div_lt_one_div_of_lt (mul_pos hC (Real.exp_pos _)) e₁).trans_le
    rw [neg_mul, Real.exp_neg] at hr
    rwa [one_div, mul_inv_rev, ← div_eq_mul_inv, div_le_iff₀' hC]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Plumbing

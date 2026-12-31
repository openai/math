module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Rolling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian.Stock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# First variations for the reduced interaction

Reflecting proof, ADS hcell. Perturb the mass on opposite rulings in
opposite directions; at the same time perturb frequency, half as much
(relative). This is the direction appearing at first order when solving
the longitude problem with a weak external field. Differentiate also
the transverse stationarity equation and test with a tangent vector;
this governs the change of the states.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

/-- Test directions (also used beyond the field bandwidth). -/
structure Pitch (χ : K → K) : Prop extends Slow χ where
  zero : integralZ circleZ χ = 0
  bounded (φ) : χ φ ≲ₖ[haze] 1

def A (χ : K → K) (a : Node) := a.i.σ * χ a.φ

def notes (χ : K → K) : Modulation :=
  fun i φ => (A χ ⟨i, φ⟩, A χ ⟨i, φ⟩/2)

def tune (χ : K → K) (t : K) : Modulation := t • notes χ

@[simp] theorem tune0 (χ) : tune χ 0 = 0 := zero_smul ..

theorem tune_m (χ t i φ) : (tune χ t i φ).1 = t * A χ ⟨i, φ⟩ := rfl
theorem tune_f (χ t i φ) : (tune χ t i φ).2 = t * (A χ ⟨i, φ⟩/2) := rfl

theorem slow_mul {f} (h : Slow f) (c) : Slow (fun x => c * f x) := by
  refine ⟨(LiftsOn.const c).mul h.lifts, h.periodic.post _,
    fun x => by rw [h.half], ?_⟩
  obtain ⟨L, k⟩ := h.lip
  refine ⟨|c| * L, fun x y => ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (k x y) (abs_nonneg _)

theorem slow_div {f} (h : Slow f) (c) : Slow (fun x => f x / c) := by
  convert slow_mul h c⁻¹ using 1
  funext x
  karith

structure Meters (x : Modulation) : Prop where
  mass (i) : Slow (fun ψ => (x i ψ).1)
  freq (i) : Slow (fun ψ => (x i ψ).2)
  mean (i) : integralZ circleZ (x i) = 0

theorem Meters.smul {x} (k : Meters x) (t : K) : Meters (t • x) := by
  refine ⟨fun i => slow_mul (k.mass i) t, fun i => slow_mul (k.freq i) t, ?_⟩
  intro i
  change integralZ circleZ (fun φ => t • x i φ) = 0
  rw [integralZ_smul, k.mean, smul_zero]

theorem Meters.valid {x} (k : Meters x)
    (size : ∀ i φ, Cart.size (x i φ) ≺ₖ tol^2) : x.Valid :=
  ⟨k.mass, k.freq, fun i φ => by kgrow [size i φ, sq_nonneg tol], k.mean⟩

variable {χ : K → K}

namespace Pitch
variable (k : Pitch χ)
include k

theorem meter : Meters (notes χ) := by
  refine ⟨fun i => slow_mul k.toSlow i.σ, fun i => slow_div (slow_mul k.toSlow i.σ) 2, ?_⟩
  intro i
  apply Prod.ext
  · rw [fst_integralZ]
    simp only [notes, A, integralZ_const_mul, k.zero, mul_zero]; rfl
  · rw [snd_integralZ]
    simp only [notes, A, div_eq_mul_inv, integralZ_mul_const, integralZ_const_mul,
      k.zero, mul_zero, zero_mul]; rfl

theorem A_bound (a) : A χ a ≲ₖ[haze] 1 := by unfold A; kgrow [k.bounded a.φ, sign_abs a.i]

theorem rotor : Rotor (fun a _ => A χ a) :=
  ⟨fun {i _} _ _ => (LiftsOn.const i.σ).mul (LiftsOn.id.fst.post k.lifts),
   fun {i} _ _ _ _ _ n => congrArg (i.σ * ·) (k.periodic _ n),
   fun _ _ _ _ _ => rfl⟩

theorem joint (i) : Lifts (fun z : K × K => tune χ z.1 i z.2) :=
  LiftsOn.id.fst.smul
    ((LiftsOn.id.snd.post (k.meter.mass i).lifts).pair
      (LiftsOn.id.snd.post (k.meter.freq i).lifts))

variable [ArcTheory] [GenericTheory]

theorem note_fog (n i φ) : Fog haze n 1 (fun _ => notes χ i φ) :=
  fog_prod_iff.mpr ⟨.constK (k.A_bound _), .constK
    (by change A χ ⟨i, φ⟩/2 ≲ₖ[haze] _; kgrow [k.A_bound ⟨i, φ⟩])⟩

theorem tune_fog (n i φ) : Fog haze n 1 (fun t => tune χ t i φ) := by
  simpa only [mul_one, tune, Pi.smul_apply] using Fog.id.smul (k.note_fog n i φ)

theorem valid {t} (a : t ∈ delta) : (tune χ t).Valid := by
  refine (k.meter.smul t).valid fun i φ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, Cart.size_smul]
  kgrow [(k.note_fog 0 i φ).bound zero_mem_delta, show High 0 t from a, tol_pow]

end Pitch

variable [Selection] [Limit] [Hart.Theory]
variable {p : Reel}

def noteU (p : Reel) χ (a : Node) (t : K) := atN (p.U (tune χ t)) a

@[simp] theorem noteU0 (p χ a) : noteU p χ a 0 = state p a := by rw [noteU, tune0]; rfl

def pace (p : Reel) χ (a : Node) := snip (noteU p χ a)

def spin (p : Reel) χ (a : Node) := kip2 (state p a) (pace p χ a)

def chord (p : Reel) (χ : K → K) : States := fun i φ =>
  perp (state p ⟨i, φ⟩) (pace p χ ⟨i, φ⟩)

theorem chord_eq (p χ a) :
    atN (chord p χ) a = pace p χ a - spin p χ a • state p a := rfl

/-- Scalar testing the cost (-interaction) operator on the curve.
Can also test operators differentiated in widths. -/
def meter (p : Reel) χ (d : List TrapD) (a : Node) (z : Orbital) (t : K) :=
  pull p a (fun b => (1+t*A χ b)*Tx p (tune χ t) d a b
    (noteU p χ b t) (noteU p χ b t) (noteU p χ a t) z)

variable [Loom] [Stages]

theorem meter0 (p χ d a z) : meter p χ d a z 0 =
    pull p a (fun b => D p d a b z) := by simp [meter, T0, D]

variable [GenericTheory] [ArcTheory]

namespace Stock
variable (h : Stock p) (k : Pitch χ)
include h k

theorem fog (n) : RatesFog n (fun _ => p) (tune χ) :=
  Stages.rates_fog (fun _ _ => h) (fun _ a => k.valid a) (fun _ _ => rfl)
    (.constK h.j_small.bound) (.constK (by kgrow [h.z_small])) (k.tune_fog n)

theorem joint : RatesJoint (fun _ => p) (tune χ) delta :=
  Stages.rates_joint (.const _) (fun i => (k.joint i).restrict _)
    (fun _ _ => h) (fun _ a => k.valid a)

theorem tuned {t} (a : t ∈ delta) :
    BranchOK false (p.pair (tune χ t)) (p.U (tune χ t)) :=
  h.branch (k.valid a)

theorem covered {t} (a : t ∈ delta) : Covered false 0 (p.U (tune χ t)) :=
  fun _ _ => ⟨((h.tuned k a).lifts _ (present_false _)).restrict _,
    fun _ _ => ((h.tuned k a).tame _ (present_false _) _).band⟩

theorem note_arc (a) : Arc (noteU p χ a) :=
  fun y => ((h.fog k 0).U a.i a.φ |>.fog 0 0 y Fin.elim0 (fun i => i.elim0)).arc

theorem note_band (a t) (b : t ∈ delta) : PhaseBand 0 0 (noteU p χ a t) :=
  ((h.tuned k b).tame _ (present_false _) _).band

theorem note_soft (a t) (b : t ∈ delta) : SoftZ (noteU p χ a t) :=
  ⟨_, h.note_band k a t b⟩

variable [IntegrationTheory]

omit [IntegrationTheory] in
theorem pace_center (a) : Centered a.i (pace p χ a) := by
  intro y
  have e t (b : t ∈ delta) : Centered a.i (noteU p χ a t) :=
    (h.tuned k b).centered _ (present_false _) _
  refine ⟨difZ_congr (near_delta.mono fun t b => (e t b y).1) _, ?_⟩
  exact (difZ_congr (near_delta.mono fun t b => (e t b y).2) _).trans
    ((((h.note_arc k a).apply y).hasDifZ zero_mem_delta 1).const_smul _).difZ

theorem pace_band (a) : Band 0 (pace p χ a) :=
  phaseBand_difZ_arc (h.note_arc k a) (h.note_band k a) zero_mem_delta 1

theorem pace_clear [TransferTheory] [FilterTheory] (i) :
    Clear 0 (fun φ => pace p χ ⟨i, φ⟩) := by
  refine ⟨?_, fun _ _ => h.pace_band k _⟩
  refine lift_der (T := fun (x : K×Y) t => p.U (tune χ t) i x.1 x.2) ?_
    (fun x _ => (h.note_arc k ⟨i, x.1⟩).apply x.2)
  have swap (S : Set (K × Y)) (f : K → K × Y → KC)
      (l : LiftsOn (Function.uncurry f) (delta ×ˢ Set.univ)) :
      LiftsOn (Function.uncurry (fun x t => f t x)) (S ×ˢ delta) :=
    l.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ b => ⟨b.2, trivial⟩)
  exact swap _ (fun t x => p.U (tune χ t) i x.1 x.2) ((h.joint k).U i)

variable [KIPTheory]

theorem tug [TransferTheory] [FilterTheory] : Tug p (chord p χ) := by
  have c a (_ : a.OK) : Centered a.i (atN (chord p χ) a) :=
    (h.ok.centered a.i (present_false _) _).perp (h.pace_center k a)
  have e i φ ψ (g : ∀ t ∈ delta, noteU p χ ⟨i, φ⟩ t = noteU p χ ⟨i, ψ⟩ t) :
      chord p χ i φ = chord p χ i ψ := by
    unfold chord
    congr 1
    · simpa using g 0 zero_mem_delta
    · exact funext fun y => difZ_congr (near_delta.mono fun _ b => congrFun (g _ b) y) _
  refine ⟨makeWave ?_ c ?_ ?_, fun a _ => kip_perp_zero (h.unit a) _, c⟩
  · intro i I
    have u := h.wave.covered i I
    have v := h.pace_clear k i
    exact v.sub (ClearOn.csmul (u.ip v) u)
  · intro i _ φ n m
    exact e _ _ _ (fun _ b => (h.tuned k b).periodic _ (present_false _) φ m)
  · intro i _ φ
    exact e _ _ _ (fun _ b => (h.tuned k b).half _ (present_false _) φ)

theorem imaginary (a) : conj (spin p χ a) = -spin p χ a := by
  have eq : (fun t => kip2 (noteU p χ a t) (noteU p χ a t)) =ᶠ[nhdsZ 0] (fun _ => 1) :=
    near_delta.mono fun _ b => ((h.tuned k b).station a.i (present_false _) a.φ).1
  have t := difZ_congr eq 1
  rw [((hasDifZ_kip2_arc (h.note_arc k a) (h.note_arc k a)
    (fun _ b => (h.note_band k a _ b).integrableZ)
    (fun _ b => (h.note_band k a _ b).integrableZ) zero_mem_delta 1)).difZ,
    noteU0, difZ_const] at t
  rw [spin, kip2_conj_symm]
  exact eq_neg_of_add_eq_zero_left t

end Stock

end

open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

section
variable [Zoom]

/-- A state along an arc, with variation given modulo infinitesimal
phase (the multiple by c). We only use c imaginary. -/
structure Trail (c : KC) (z z' : Orbital) (Z : K → Orbital) : Prop where
  arc : Arc Z
  band (t) : t ∈ delta → Band 0 (Z t)
  zero : Z 0 = z
  dif : (fun y => difZ (fun t => Z t y) 0 1) = z' + c • z

variable {c : KC} {z z' u u' : Orbital} {Z U : K → Orbital}

theorem Trail.soft (k : Trail c z z' Z) {t} (a : t ∈ delta) : SoftZ (Z t) :=
  ⟨_, k.band _ a⟩

theorem Trail.d [QuadTheory] (k : Trail c z z' Z) :
    difZ Z 0 1 = z'+c • z :=
  (hasDifZ_state_arc k.arc (fun _ => k.soft) zero_mem_delta 1).difZ.trans k.dif

theorem trail_const (c) (h : Band 0 z) : ∃ Z, Trail c z 0 Z := by
  refine ⟨fun t => z + t • c • z, ?_, ?_, by simp, ?_⟩
  · exact fun y => (Arc.const _).add (Arc.id.smul (Arc.const _))
  · intro t _
    exact h.add ((h.const_smul c).const_smul t)
  · funext y
    simp only [Pi.add_apply, Pi.smul_apply]
    apply HasDifZ.difZ
    refine ((HasDifZ.const (z y)).add (HasDifZ.id.smul
      (HasDifZ.const (c • z y)))).congr_value ?_
    simp

variable [IntegrationTheory] [KIPTheory]

theorem Trail.arc_kip (k : Trail c z z' Z) (g : Trail c u u' U) :
    Arc (fun t => (kip2 (Z t) (U t)).re) :=
  (arc_kip2 k.arc g.arc (fun _ a => (k.band _ a).integrableZ)
    (fun _ a => (g.band _ a).integrableZ)).re

theorem Trail.kip (k : Trail c z z' Z) (g : Trail c u u' U) (i : conj c = -c) :
    HasDifZ (fun t => (kip2 (Z t) (U t)).re) 0 1
      ((kip2 z' u).re + (kip2 z u').re) := by
  have d := hasDifZ_kip2_arc k.arc g.arc (fun _ a => (k.band _ a).integrableZ)
    (fun _ a => (g.band _ a).integrableZ) zero_mem_delta 1
  rw [k.zero, g.zero, k.dif, g.dif, kip2_add_left, kip2_add_right, kip2_smul_left,
    kip2_smul_right, i, neg_mul, add_add_add_comm, neg_add_cancel, add_zero] at d
  rw [← KC.add_re]
  exact d.linear KC.reₗ

end

variable [Request] [Design] [Block] [Selection]

def noteW (p : Reel) χ (a : Node) (t : K) := (p.pair (tune χ t)).width a.i a.φ

variable [Limit] [Hart.Theory] [Loom] [Stages]

theorem noteW0 (p χ a) : noteW p χ a 0 = width p a.i := by rw [noteW, tune0, w0]

namespace Stock

variable {p : Reel} {χ : K → K}
variable (h : Stock p)
include h

theorem w_eq (a) : noteW p χ a =
    fun t => width p a.i / K.sqrt (1+t*(A χ a/2)) := by
  funext t
  rw [← noteW0 p χ a]
  simp only [noteW, Pairing.width, Pairing.D, Reel.pair, one_mul, tune_f, zero_mul, add_zero, mul_one]
  rw [K.sqrt_mul (h.freq_pos _).le, div_mul_eq_div_div]

variable [ElemTheory]

theorem w_d (a) : difZ (noteW p χ a) 0 1 / noteW p χ a 0 = -(A χ a/4) := by
  rw [noteW0, div_eq_iff (h.wn _), h.w_eq]
  apply HasDifZ.difZ
  have m : HasDifZ (fun t : K => t) 0 1 1 := HasDifZ.id
  refine ((HasDifZ.const (width p a.i)).div
    (((HasDifZ.const 1).add (m.mul (HasDifZ.const (A χ a/2)))).sqrt (by simp))
    (by simp)).congr_value ?_
  simp
  karith

variable [GenericTheory] [ArcTheory]
variable (k : Pitch χ)
include k

theorem w_arc (a) : Arc (noteW p χ a) := by
  have f : Fog haze 0 1 (fun t => 1+t*(A χ a/2)) :=
    Fog.one.add (Fog.id.mul_right (.constK (by kgrow [k.A_bound a])))
  have g := (f.sqrt (by simp; exact .rfl) (by simp)).inv .rfl
  rw [h.w_eq]
  simp only [div_eq_mul_inv (width p a.i)]
  exact (Arc.const _).mul g.arc

theorem w_high {a : Node} (f : a.OK) (t) (b : t ∈ delta) :
    High 0 (noteW p χ a t /noteW p χ a 0 - 1) := by
  have m s (g : s ∈ delta) : ExactPrice 0 (noteW p χ a s) :=
    (h.sound (k.valid g)).width_exact f _
  have H := (h.w_arc k a).high_sub (fun _ g => (m _ g).price) b zero_mem_delta
  rw [div_sub_one (m _ zero_mem_delta).ne_zero]
  kgrow [H, m _ zero_mem_delta]

variable [IntegrationTheory]

omit [ElemTheory] [IntegrationTheory] in
theorem trail (a) :
    Trail (spin p χ a) (state p a) (atN (chord p χ) a) (noteU p χ a) :=
  ⟨h.note_arc k a, h.note_band k a, noteU0 .., (by rw [chord_eq, sub_add_cancel]; rfl)⟩

end Stock

def kit (p : Reel) (a b : Node) (d) :=
  logTrapβ d (width p a.i) (width p b.i) (θ a b)

def ket (p : Reel) χ (a b : Node) (d) (t) :=
  logTrapβ d (noteW p χ a t) (noteW p χ b t) (θ a b)
    (noteU p χ b t) (noteU p χ b t) (noteU p χ a t)

/-- Gauge-corrected variation of one endpoint ket. -/
def kick (p : Reel) χ (a b : Node) (d) :=
  let k := kit p a b
  let v := atN (chord p χ)
  let u := state p
  k d (v b) (u b) (u a) +
  k d (u b) (v b) (u a) +
  k d (u b) (u b) (v a) +
  (-(A χ a/4)) • k (.s::d) (u b) (u b) (u a) +
  (-(A χ b/4)) • k (.t::d) (u b) (u b) (u a)

variable [ArcTheory] [GenericTheory] [IntegrationTheory]
  [ElemTheory] [QuadTheory] [KIPTheory]

namespace Stock

variable {p : Reel} {χ : K → K}
variable (h : Stock p) (k : Pitch χ)
include h k

theorem ket_trail {a b : Node} (r : Link a b) (d) :
    Trail (spin p χ a) (kit p a b d (state p b) (state p b) (state p a))
      (kick p χ a b d) (ket p χ a b d) := by
  have u := h.trail k a
  have v := h.trail k b
  have pos x t (s : t ∈ delta) : noteW p χ x t ≠ 0 :=
    ((h.sound (k.valid s)).width_pos (present_false _) _).ne'
  have ratio t (s : t ∈ delta) : Price (0-0) (noteW p χ a t /noteW p χ b t) := by
    have m := h.sound (k.valid s)
    exact (m.width_exact r.ok _).price.div (m.width_exact r.symm.ok _).low
  have oa : Arc (fun _ : K => θ a b) := .const _
  constructor
  · exact arc_logTrapβ v.arc v.arc u.arc (h.w_arc k a) (h.w_arc k b) oa
      v.band v.band u.band le_rfl le_rfl (ratio _ zero_mem_delta)
      (by simpa using h.w_high k r.ok)
      (by simpa using h.w_high k r.symm.ok)
      (fun t _ => by simp) d
  · intro t s
    exact band_logTrapβ (v.band t s) (v.band t s) (u.band t s) le_rfl le_rfl
      (pos a t s) (pos b t s) (ratio t s) ..
  · simp [ket, noteW0, kit]
  have w := hasDifZ_logTrapβ_arc v.arc v.arc u.arc (h.w_arc k a) (h.w_arc k b) oa
    (fun _ => v.soft) (fun _ => v.soft) (fun _ => u.soft)
    zero_mem_delta (pos a _ zero_mem_delta) (pos b _ zero_mem_delta) d 1
  dsimp only at w
  rw [u.d, v.d, u.zero, v.zero, h.w_d, h.w_d, noteW0, noteW0, difZ_const, zero_smul, add_zero] at w
  suffices wd : HasDifZ (ket p χ a b d) 0 1
      (kick p χ a b d + spin p χ a • kit p a b d (state p b) (state p b) (state p a)) from
    funext fun y => (wd.apply y).difZ
  refine w.congr_value ?_
  rw [logTrapβ_add_w, logTrapβ_add_v, logTrapβ_add_u, logTrapβ_smul_w,
    logTrapβ_smul_v, logTrapβ_smul_u, h.imaginary k, neg_smul]
  simp only [kick, kit]
  abel

variable {a : Node}

omit [IntegrationTheory] [ElemTheory] [KIPTheory] in
theorem ket_clear (i : a.OK) {t} (s : t ∈ delta) {j} (g : j ∈ active false) (d) :
    Clear 0 (fun x => ket p χ a (a.opp j x) d t) := by
  have q := h.sound (k.valid s)
  have u := h.covered k s
  have l := (LiftsOn.const (U := Set.univ) a.φ).sub LiftsOn.id
  have v := (u j g).comp l (fun _ _ => trivial)
  exact Pairing.clear_trap_cross v v
    ((u _ i).comp (.const a.φ) (fun _ _ => trivial))
    (.const (noteW p χ a t))
    (l.post (q.width_lifts (present_false j)))
    (((LiftsOn.const _).mul ((LiftsOn.const a.φ).sub l)).div (.const 2) (by intros; norm_num))
    le_rfl le_rfl
    (fun _ _ => (q.width_pos (present_false _) _).ne')
    (fun _ _ => (q.width_pos (present_false _) _).ne')
    (fun _ _ => (q.width_exact i _).price.div (q.width_exact g _).low)
    d

end Stock

def fee (p : Reel) χ d (a b : Node) z z' :=
  A χ b * D p d a b z - (A χ a / 4) * D p (.s::d) a b z -
    (A χ b / 4) * D p (.t::d) a b z + D p d a b z' +
  T p d a b (state p b) (state p b) (atN (chord p χ) a) z +
  E p d a b (atN (chord p χ) b) z

variable {p : Reel} {χ : K → K} {a b : Node}
variable {Z : K → Orbital} {z z' : Orbital}

namespace Stock
variable (h : Stock p) (k : Pitch χ)
include h k

theorem fee_d (d) (e : Link a b) (u : Trail (spin p χ a) z z' Z) :
    HasDifZ (fun t => (1+t*A χ b) * (kip2 (Z t) (ket p χ a b d t)).re)
      0 1 (fee p χ d a b z z') := by
  have g := h.ket_trail k e d
  have m : HasDifZ (fun t : K => t) 0 1 1 := HasDifZ.id
  refine (((HasDifZ.const _).add (m.mul (.const _))).mul
    (u.kip g (h.imaginary k a))).congr_value ?_
  simp only [u.zero, g.zero, kick, kip2_add_right, kip2_real_right, KC.add_re, KC.smul_re,
    fee, D, E, T, kit]
  karith

theorem meter_d (i : a.OK) (u : Trail (spin p χ a) z z' Z) (d) :
    HasDifZ (fun t => meter p χ d a (Z t) t) 0 1
      (pull p a (fun b => fee p χ d a b z z')) := by
  let f t b := (1+t*A χ b) * (kip2 (Z t) (ket p χ a b d t)).re
  change HasDifZ (fun t => pull p a (f t)) _ _ _
  unfold pull
  refine HasDifZ.sum fun j J => ?_
  have e x : Link a (a.opp j x) := ⟨i, J⟩
  refine HasDifZ.const_smul
    ((hasDifZ_integralZ_arc (f := fun t x => heat x * f t (a.opp j x))
      1 ?_ ?_ zero_mem_delta).congr_value ?_) _
  · intro x _
    exact (Arc.const _).mul (((Arc.const _).add (Arc.id.mul (.const _))).mul
      (u.arc_kip (h.ket_trail k (e x) d)))
  · intro t s
    have l : Lifts (fun x => A χ (a.opp j x)) :=
      (LiftsOn.const j.σ).mul (((LiftsOn.const a.φ).sub LiftsOn.id).post k.lifts)
    have v := (ClearOn.const (u.band t s)).ip
      (h.ket_clear k i s (mem_filter.mp J).1 d)
    exact ((heat_lifts.mul (((LiftsOn.const 1).add ((LiftsOn.const t).mul l)).mul v.re)).restrict _).integrableZ
  · exact integralZ_congr fun x _ =>
      ((h.fee_d k d (e x) u).const_smul (heat x)).difZ

omit [ElemTheory] in
theorem meter_op {t} (s : t ∈ delta) (u : SoftZ z) :
    meter p χ [] a z t =
    (kip2 z ((p.pair (tune χ t)).op false (p.U (tune χ t)) a.i a.φ (noteU p χ a t))).re :=
  (h.pot (a := a) (k.valid s) (h.covered k s) (h.covered k s) (h.note_soft k a t s) u).symm

omit [ElemTheory] in
theorem meter_fixed {t} (s : t ∈ delta) (u : SoftZ z) :
    meter p χ [] a z t =
    meter p χ [] a (noteU p χ a t) t * (kip2 z (noteU p χ a t)).re := by
  rw [h.meter_op k s u, h.meter_op k s (h.note_soft k a t s)]
  change _ = (p.pair (tune χ t)).cost false (p.U (tune χ t)) a.i a.φ * _
  simp only [noteU, atN]
  rw [((h.tuned k s).station a.i (present_false _) a.φ).2,
    kip2_real_right, KC.smul_re]

omit k [ArcTheory] [ElemTheory] in
theorem self0 : meter p χ [] a (state p a) 0 = debt p a := by
  rw [meter0]
  unfold D
  rw [← h.rent_eq (h.soft _) (h.soft _)]
  rfl

theorem fee_fixed (i : a.OK) (f : Band 0 z) (l : kip2 (state p a) z = 0) :
    pull p a (fun b => fee p χ [] a b z 0) =
    debt p a * (kip2 z (atN (chord p χ) a)).re := by
  obtain ⟨Z, u⟩ := trail_const (spin p χ a) f
  have v := h.trail k a
  have e := difZ_congr
    (near_delta.mono fun t s => h.meter_fixed (a := a) k s (u.soft s)) 1
  rw [(h.meter_d k i u []).difZ,
    ((h.meter_d k i v []).mul (u.kip v (h.imaginary k a))).difZ] at e
  rw [u.zero, v.zero, h.self0, ortho l] at e
  simpa using e

end Stock

/-- Mixed drive from a mass-and-frequency direction to a given
transverse test. Integrates to the mixed block of the Hessian. -/
def knock (p : Reel) χ (a b : Node) z :=
  -(A χ b * D p [] a b z) + (A χ a - A χ b) / 4 * D p [.s] a b z

def echo (p : Reel) χ (v : States) :=
  toss p (fun a b => knock p χ a b (atN v a))

variable [TransferTheory] [FilterTheory]

namespace Stock

variable (h : Stock p) (k : Pitch χ)
include h k

theorem knock_test (i : a.OK) (f : Band 0 z) (l : kip2 (state p a) z = 0) :
    pull p a (fun b => knock p χ a b z) = test p (chord p χ) a z := by
  have u := h.tug k
  have s : SoftZ z := ⟨_, f⟩
  change _ = (kip2 z (rent p a (atN (chord p χ) a) -
    debt p a • atN (chord p χ) a)).re + (kip2 z (tax p (chord p χ) a)).re
  rw [kip2_sub_right, kip2_real_right, KC.sub_re, KC.smul_re,
    h.rent_eq (u.soft a i) s, h.tax_eq u s, ← h.fee_fixed k i f l,
    ← pull_sub, ← pull_add]
  refine pull_congr fun b _ => ?_
  have d0 : D p [] a b 0 = 0 := by simp [D, T]
  rw [knock, fee, h.D_t l, d0]
  karith

theorem resonance {v} (t : Tug p v) :
    echo p χ v = costForm p (chord p χ) v := by
  unfold echo costForm toss
  refine rink_congr fun a i => ?_
  exact h.knock_test k (a := a) (z := atN v a) i (t.wave.band _ i _) (t.tangent a i)

end Stock

/-- Variation integrand when testing an endpoint against itself. -/
def hitFee (p : Reel) χ d a b :=
  A χ b * L p d a b - (A χ a/4)*L p (.s::d) a b -
    (A χ b/4)*L p (.t::d) a b + 2*D p d a b (atN (chord p χ) a) +
    2*D p (d.map TrapD.swap) b a (atN (chord p χ) b)

namespace Stock

variable (h : Stock p) (k : Pitch χ)
include h k

theorem self_d (i : a.OK) (d) :
    HasDifZ (fun t => meter p χ d a (noteU p χ a t) t) 0 1
      (pull p a (hitFee p χ d a)) := by
  refine (h.meter_d k i (h.trail k a) d).congr_value (pull_congr fun b j => ?_)
  rw [fee, hitFee, h.charge j d ((h.tug k).soft b j.ok),
    h.adj d (h.soft b) (h.soft b) ((h.tug k).soft a i) (h.soft a)]
  simp only [L, D]
  karith

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian

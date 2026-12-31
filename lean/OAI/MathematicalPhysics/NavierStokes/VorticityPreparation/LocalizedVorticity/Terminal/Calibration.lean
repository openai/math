module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
public import OAI.Analysis.HeatKernel.Kernel
public import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketDipoleEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Readout
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Finance

/-!
# Photographic calibration

Interface between the optical capabilities of a tile (low side;
see `Negative`) and promotion to solvers for our terminals (high side;
see `Focus`). Domain of the capability; references (such as exactly
posed templates); calibration facts such as the impulse vector
basis. Prove the calibrations here.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Terminal

open Set
open scoped FastVector Finance

/-!
## Solo firing range at a terminal

This is the seam between cable compilation (low) and auxiliary
solvers (high). A solo tile works on a domain with independent
bus marks; its header quotes a fee bounding all inlet fees, and
equal to **every** outlet fee. We allow every mark in the disk
priced from this fee. This is enough range to

* amortize estimates analytically into the interior, even at
  mark zero;
* play a field tiny in one lane at Unit scale and *reduce*
  that lane's bus mark accordingly, keeping the total input
  field unchanged.

Denote the resulting capability `Lamp`. It is local: not asserting
outer containment (used for `Radiant` only after positioning), and
can even include storage badge allowances in the ambient. Additional
calibrations (poses etc.) are priced on the same domain.
-/

section

variable {ι κ σ : Type}

abbrev width (E : ℝ) := E ^ (2e-11 : ℝ)
abbrev tariff (c : Caps) (E : ℝ) := Icc (c.Q ^ (-2 : ℝ)) (bill c E)

/-- Capped packet domain, a little wider than advertised. -/
structure Batch (E : ℝ) (a : Board ι) (x : ι → VF) : Prop where
  has : a.Has x
  sup : ∀ i, SupLe (x i) (width E)

/-- Experiment in shooting range of the lamp. -/
structure Trial (c : Caps) (E : ℝ) (B : Set R3) (f : ℝ)
    (T : Tile ι κ σ) (e : Env) (x : ι → VF) (α : σ → ℂ) : Prop extends Batch E T.A x where
  spring : c.Spring B E T.score.I e
  marks : ∀ i, Charges c E f (α i)

/-- Ready and fires with controlled outputs for every trial at badge `B` and price `f`. -/
structure Lamp (c : Caps) (E : ℝ) (B : Set R3) (f : ℝ) (T : Tile ι κ σ) : Prop where
  allows : c.Allows E
  fee : f ∈ tariff c E
  ready : T.Ready c
  inlet : ∀ i, T.A.fee i ≤ f
  outlet : ∀ i, T.B.fee i = f
  fires {e x α} : Trial c E B f T e x α → T.Fires c e x α E
  bound {e x α} : Trial c E B f T e x α → ∀ i, SupLe (T.out c e x α i) c.V

/-- Erasure tile (also useful if interested in the emission). -/
def eraser (c : Caps) (E : ℝ) (x : ι → R3) (f r : ℝ) (S : MotionSchedule) :
    Tile ι Empty ι where
  A := board c E x f r
  B := .empty
  src := id
  dst := Empty.elim
  score := S

/-- Prototype: one bus per lane. -/
def panel (a b : Board ι) (S : MotionSchedule) : Tile ι ι ι := ⟨a, b, id, id, S⟩

/-- Jets on a cable exit, and a tiny uncut error to interpolate out. -/
def Leap (c : Caps) (k : ℕ) (y : VF) : Prop :=
  ∃ g, Jets k (c.N ^ (0.004 : ℝ)) g ∧ SupLe (y - g) (c.j 8400)⁻¹

/-- Lamp achieving the reference `H` to within the absolute error, with access to a jet leap. -/
structure Focus (c : Caps) (E : ℝ) (B : Set R3) (f : ℝ)
    (H : ι → VF → VF) (T : Tile ι ι ι) : Prop extends Lamp c E B f T where
  offset {e x α} : Trial c E B f T e x α →
    ∀ i, SupLe (T.out c e x α i - H i (x i)) (E ^ (-2 : ℝ))
  leap {e x k} : Trial c E B f T e x 0 → (∀ i, SupLe (x i) 1) →
    Dear c E k T.score.I e → ∀ i, Leap c k (T.out c e x 0 i)

namespace Earnings
variable {c : Caps} {E : ℝ}

@[scoped trop_rule] theorem cost_cap : cap E = E ^ (1e-11 : ℝ) := rfl

@[scoped trop_rule] theorem cost_bill : bill c E = cap E * (c.cell E).unit := rfl
end Earnings

/-! ### Elementary charge arithmetic -/

variable {c : Caps} {E f : ℝ} {z : ℂ}
open scoped Finance Book.Fees Earnings

theorem duties_tariff [c.Funds] (he : c.Allows E) : c.Duties ⊆ tariff c E :=
  Icc_subset_Icc (by finance) (by finance [he])

namespace Charges

theorem bound (h : Charges c E f z) : ‖z‖ * f ≤ bill c E := h

theorem one (hf : f ∈ tariff c E) : Charges c E f 1 := by
  unfold Charges
  rw [norm_one, one_mul]
  exact hf.2

variable [c.Funds]

theorem zero (he : c.Allows E) : Charges c E f 0 := by
  unfold Charges
  rw [norm_zero, zero_mul]
  pay [he]

theorem service (he : c.Allows E) (hf : f ∈ c.Duties) (hz : ‖z‖ ≤ c.Q / c.high) :
    Charges c E f z := by
  unfold Charges
  finance [he, hf.2, hz]

theorem size (h : Charges c E f z) (he : c.Allows E) (hf : f ∈ tariff c E) :
    ‖z‖ ≤ c.Q ^ (4 : ℝ) := by finance [he, hf.1, h.bound]

end Charges

end

/-!
## Two optical settings for a lamp

`film` tile sends to the posed template, times the register read.
`shower` tile sends the input packet to standard heat.
-/

section

variable {ι : Type}

abbrev film (c : Caps) (E : ℝ) (x : ι → R3) (f r : ℝ) :=
  panel (stock c E x r) (board c E x f (radius c))

abbrev shower (c : Caps) (E : ℝ) (x : ι → R3) (f r s : ℝ) :=
  panel (board c E x f r) (board c E x f s)

def posed (c : Caps) (p : Look) (g : VF) := c.reg.read g • target c p

abbrev Portrait (c : Caps) (E : ℝ) (B : Set R3) (x : ι → R3)
    (p : ι → Look) (f r : ℝ) (S : MotionSchedule) :=
  Focus c E B f (fun i => posed c (p i)) (film c E x f r S)

abbrev Shower (c : Caps) (E : ℝ) (B : Set R3) (x : ι → R3)
    (f r s : ℝ) (S : MotionSchedule) :=
  Focus c E B f (fun _ => heat (1 : ℝ)) (shower c E x f r s S)

theorem posed_smul (c : Caps) (p : Look) (z : ℂ) (g : VF) :
    posed c p (z • g) = z • posed c p g := by
  rw [posed, posed, map_smul, smul_eq_mul, mul_smul]

open _root_.MeasureTheory in
theorem heat_smul (t : ℝ) (z : ℂ) (g : VF) : heat t (z • g) = z • heat t g := by
  by_cases ht : t = 0
  · simp [ht]
  funext x
  simp only [Pi.smul_apply, heat, ite_eq_right ht, convolution_lsmul]
  simp_rw [smul_comm (gaussianKernel t _) z]
  rw [integral_smul]

end

/-!
## Heat of compact packets

Some facts about the reference heat, including pre-periodization tail.
-/

section

open Metric

variable {N A t : ℝ} {f : VF}

structure Cloud (N : ℝ) : Prop where
  tail {t : ℝ} : t ∈ Ioc (0 : ℝ) 1 → ∀ {x f A}, SupLe f A →
    (∀ y ∈ ball x (N ^ (0.15 : ℝ)), f y = 0) →
    ‖heat t f x‖ ≤ Real.exp (-(N ^ (0.15 : ℝ))) * A

open Filter in
theorem cloud : ∀ᶠ N in atTop, Cloud N := by
  obtain ⟨C, -, tail⟩ := heat_tail (d := 3) (E := C3)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_atTop.mp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.15)) C]
    with N one pow
  constructor
  intro t ht x f A h off
  have grow : N ^ (0.15 : ℝ) ≤ N ^ (0.15 : ℝ) / √t := by pay [one, ht.1, ht.2]
  refine (tail h ht.1 (pow.trans grow) off).trans (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  exact Real.exp_le_exp.mpr (neg_le_neg grow)

theorem Cloud.far (hc : Cloud N) (ht : t ∈ Ioc 0 1)
    (pack : IsPacket (N ^ (0.15 : ℝ)) f) (hf : SupLe f A)
    {x : R3} (hx : 2 * N ^ (0.15 : ℝ) ≤ ‖x‖) :
    ‖heat t f x‖ ≤ Real.exp (-(N ^ (0.15 : ℝ))) * A := by
  apply hc.tail ht hf
  intro y hy
  apply pack.supp
  rw [mem_ball, dist_comm, dist_eq_norm_sub] at hy
  linarith only [hy, hx, norm_le_norm_sub_add x y]

end

/-!
## Calibrating the posed profiles

We never try to infer an integral moment just from a sup norm
approximation by an infinite-support field. We use dipole stability
for comparing to the heat of a compact packet.
-/

section

open Filter _root_.MeasureTheory
open scoped ContDiff

namespace Look
variable (p : Look) {f : VF} {A : ℝ}

theorem scale (z : ℂ) (f : VF) : p.map (z • f) = z • p.map f :=
  by funext; simp only [map, Pi.smul_apply, map_smul]

theorem packet (h : IsPacket A f) : IsPacket (A + ‖p.offset‖) (p.map f) :=
  (h.spin (cycle_det _)).shift p.offset

theorem sup (h : SupLe f A) : SupLe (p.map f) A :=
  fun _ => h.spin (cycle p.turn) _

theorem dipole_map (h : IsPacket A f) :
    dipole (p.map f) = ofRealMat ℂ (cycle p.turn : Mat 3 3) (dipole f) := by
  have g := h.spin (cycle_det p.turn)
  exact (g.dipole_shift _).trans
    (dipole_spin h (cycle_det _))

theorem jets {k} (h : Jets k A f) : Jets k A (p.map f) := by
  let C := cycle p.turn
  have isom (D : R3 ≃ₗᵢ[ℝ] R3) : ‖(D : Mat 3 3)‖ = 1 := D.norm_toContinuousLinearMap
  have jf : Jets k A (f ∘ C.symm) := fun x _ =>
    JetBoundAt.precomp (C.symm : Mat 3 3) (h.everywhere _)
      (by rw [isom, one_mul])
  have jj := jf.map ((ofRealMat ℂ (C : Mat 3 3)).restrictScalars ℝ)
  rw [ContinuousLinearMap.norm_restrictScalars, norm_ofRealMat,
    isom, one_mul] at jj
  simp only [map, sub_eq_add_neg, add_comm _ (-p.offset)]
  exact jj.shift (-p.offset)

end Look

theorem heated
    {f : VF} {A t : ℝ} (ht : 0 < t) (sol : Sol f) (jets : Jets 2 A f) :
    Sol (heat t f) ∧ Jets 2 A (heat t f) := by
  have bc {k} (hk : k ≤ 2) : BoundedContDiff k f := (jets.order hk).bcOn zero_lt_one
  have zero := bc (Nat.zero_le _)
  rw [← anisoHeat_scalar zero ht.le]
  refine ⟨⟨contDiff_anisoHeat zero ht le_rfl, ?_⟩, anisoHeat_jetOn (bc le_rfl) jets _⟩
  rw [coordDivergence_anisoHeat (bc (by decide)), sol.div]
  ext1; simp [anisoHeat]

variable {c : Caps}

theorem exposure_time (c : Caps) [c.Funds] : (Real.log c.N)⁻¹ ∈ Ioc (0 : ℝ) 1 := by
  have h : 1 ≤ Real.log c.N :=
    (Real.le_log_iff_exp_le (by pay)).mpr (Real.exp_one_lt_three.le.trans (by pay))
  exact ⟨by pay [h], by pay [h]⟩

abbrev tray (c : Caps) := c.N ^ (0.5 : ℝ)

/-- Budget and static facts about the register for all calibrations. -/
structure Calibration (c : Caps) : Prop where
  reg : c.reg.Good c.N
  cost : readCost ≤ c.N ^ (0.0001 : ℝ)
  cheap : extractCost ≤ c.N
  scissors : c.Scissors
  cloud : Cloud c.N
  light (p : Look) : SupLe (target c p) 10
  axis : ‖dipole c.reg.profile - unitVec 0‖ ≤ c.N ^ (-9 : ℝ)
  diffuse {f g : VF} {A B t : ℝ} :
    IsPacket (tray c) f → IsPacket (tray c) g →
    t ∈ Ioc 0 1 → SupLe f A → SupLe (g - heat t f) B →
    ‖dipole g - dipole f‖ ≤
      c.N ^ 3 * B + Real.exp (-(c.N ^ (0.2 : ℝ))) * A

theorem fill {x y A B} (h : SupLe (x - y) A) (g : SupLe y B) : SupLe x (A + B) := by
  simpa using h.add g

namespace Calibration
variable (m : Calibration c)
include m

theorem polar : ofRealVec ℂ (reVec ℂ (dipole c.reg.profile)) = dipole c.reg.profile :=
  m.reg.toIsPacket.dipole_real m.reg.real

variable [c.Funds]

theorem axis_close (j) : ‖basis c j - unitVec j‖ ≤ c.N ^ (-8 : ℝ) := by
  rw [basis, ← cycle_axis, ← map_sub, LinearIsometryEquiv.norm_map, ← norm_ofRealVec (𝕜 := ℂ),
    map_sub, polar m, ofRealVec_unitVec]
  exact m.axis.trans (by pay)

theorem measure {p : Look} (hp : ‖p.offset‖ ≤ 1) {z : ℂ} {y : VF} {A}
    (hy : IsPacket (tray c) y) (near : SupLe (y - z • target c p) A) :
    ‖dipole y - z • ofRealVec ℂ (basis c p.turn)‖ ≤
      c.N ^ 3 * A + c.V⁻¹ * ‖z‖ := by
  rw [target, ← heat_smul] at near
  have step := m.diffuse (((p.packet m.reg.toIsPacket).mono (by pay [hp])).smul z)
    hy (exposure_time c) ((p.sup m.reg.bd).smul z) near
  have eq : dipole (p.map c.reg.profile) = ofRealVec ℂ (basis c p.turn) := by
    rw [p.dipole_map m.reg.toIsPacket]
    nth_rw 1 [← polar m]
    exact ofRealMat_ofRealVec ..
  rw [dipole_smul, eq] at step
  have tail : Real.exp (-(c.N ^ (0.2 : ℝ))) ≤ c.V ^ (-2 : ℝ) := by
    pay [Real.exp_log (by pay : 0 < c.V), lin% (by pay :
      2 * Real.log c.V ≤ c.N ^ (0.2 : ℝ))]
  exact step.trans (add_le_add le_rfl (by pay [tail]))

omit [c.Funds] in
theorem read_bound {x A} (h : SupLe x A) :
    ‖c.reg.read x‖ ≤ c.N ^ (0.0001 : ℝ) * A :=
  (m.reg.read_bd h).trans (mul_le_mul_of_nonneg_right m.cost h.nonneg)

section
variable {E A : ℝ} {x y : VF} {j : Fin 3} {z : ℂ}

theorem picture {p : Look} (he : c.Allows E) (hp : ‖p.offset‖ ≤ 1)
    (hx : SupLe x A) (hy : IsPacket (radius c) y)
    (near : SupLe (y - posed c p x) (E ^ (-2 : ℝ) * A)) :
    Picture c E p x y A :=
  ⟨(fill near ((m.light _).smul _)).mono (by pay [he, hx.nonneg, read_bound m hx]),
    near.mono (by pay [he, hx.nonneg]),
    (measure m hp (hy.mono (by pay)) near).trans (by pay [he, hx.nonneg, read_bound m hx])⟩

theorem imprint (he : c.Allows E) (hy : IsPacket (tray c) y)
    (near : SupLe (y - z • target c ⟨0, j⟩) (E ^ (-0.3 : ℝ) * ‖z‖)) :
    Imprint c E j z y :=
  ⟨(fill near ((m.light _).smul _)).mono (by pay [he]),
    (measure m (by simp) hy near).trans (by pay [he])⟩

theorem ink (he : c.Allows E) (hx : Styled c E z x) (hy : IsPacket (radius c) y)
    (h : ∀ A, SupLe x A → Picture c E ⟨0, j⟩ x y A) : Ink c E j z y := by
  have pic := h _ (fill hx (SupLe.smul m.reg.bd z))
  have err := read_bound m hx
  rw [map_sub, map_smul, m.reg.read_profile, smul_eq_mul, mul_one] at err
  have near : SupLe (y - z • target c ⟨0, j⟩) (E ^ (-0.4 : ℝ) * ‖z‖) := by
    rw [← sub_add_sub_cancel _ (c.reg.read x • target c ⟨0, j⟩) _, ← sub_smul]
    exact (pic.sup.add ((m.light _).smul _)).mono (by pay [he, err])
  exact ⟨m.imprint he (hy.mono (by pay)) (near.mono (by pay [he])), near⟩

end

/-- Trim the posed target itself for comparisons across storage. -/
theorem icon {E} (he : c.Allows E) (j) :
    ∃ g, IsPacket (radius c) g ∧ Jets 2 (c.N ^ (100 : ℝ)) g ∧
      SupLe (g - target c ⟨0, j⟩) (E ^ (-1 : ℝ)) := by
  let p : Look := ⟨0, j⟩
  let d : Port := ⟨0, 1⟩
  have pt : IsPacket (c.N ^ (0.15 : ℝ)) (p.map c.reg.profile) :=
    (p.packet m.reg.toIsPacket).mono (by dsimp [p]; rw [norm_zero]; pay)
  obtain ⟨sol, jets⟩ : Sol (target c p) ∧ Jets 2 c.N (target c p) :=
    heated (exposure_time c).1 pt.toSol (p.jets m.reg.jets)
  have depth : 2 ≤ c.depth := (by decide : 2 ≤ 100).trans (inferInstance : c.Funds).min_depth
  refine ⟨d.extract (radius c) (target c p),
    d.extract_isPacket (by pay) sol,
    (m.scissors.extract depth (d := d) ⟨zero_lt_one, le_rfl⟩ (by pay) jets).weaken (by pay),
    (d.sup_extract_sub (by pay) sol.cont
      (A := Real.exp (-(c.N ^ (0.15 : ℝ))) * 10) ?_ ?_).mono ?_⟩
  · intro x _
    simp only [d, p, Port.localize, one_smul, zero_add, sub_self, norm_zero]
    positivity
  · exact fun x hx => m.cloud.far (exposure_time c) pt (p.sup m.reg.bd) (by pay [hx])
  · have tail : Real.exp (-(c.N ^ (0.15 : ℝ))) ≤ c.V⁻¹ := by
      pay [Real.exp_log (by pay : 0 < c.V), lin% (by pay :
        Real.log c.V ≤ c.N ^ (0.15 : ℝ))]
    pay [he, tail, m.cheap]

end Calibration

theorem calibration
    [Wash.API] :
    ForCaps Calibration := by
  intro _ c h
  have t := h.grows_N.tendsto
  have cost := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0001)).comp t
  filter_upwards [h.funds, cost.eventually (eventually_ge_atTop readCost),
    t.eventually (eventually_ge_atTop extractCost), forCaps_scissors h,
    t.eventually cloud, t.eventually DipoleAPI.profile, t.eventually DipoleAPI.diffuse,
    Book.kit_good h]
    with i fund price cheap scissors tails basis dipole kit
  have reg := kit.toGood
  exact ⟨reg, price, cheap, scissors, tails,
    fun p => norm_heat_le (exposure_time _).1.le (p.sup reg.bd),
    basis _ reg, dipole⟩

end

end VorticityPreparation.LocalizedVorticity.Terminal

end

end OAI.MathematicalPhysics.NavierStokes

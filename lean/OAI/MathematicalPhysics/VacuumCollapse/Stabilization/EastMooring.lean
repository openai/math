module

public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVRoundColumn
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualBrick
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Relating spectral and periodic obstructions

This is for a fixed cell with a spectral frame, and a second,
generally unrelated periodic border. The seam identity gives exact
left-right equivalence of (also **nearby**) linear obstructions whenever
both comparison matrices are invertible. At a semisimple packet of
multiplier one, it also identifies the two second-order obstructions.

At such a packet we can always choose a border adapted to the spectral
frame.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Trim
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "H" => Phase (Ten ℝ)

variable {d : ℕ} (t : Trim d)
variable (γ : ℕ) (P β : ℝ) (h : Cell) (R : H →ₗ[ℝ] V d)

local notation "r" => h.ret γ P β

@[expose] public section

/-- Packet kick of the actuator. -/
def aim : V d →L[ℝ] V d :=
  ((r).get R ∘ₗ (r).kick ∘ₗ t.emit).toContinuousLinearMap

/-- Packet data of periodic bordered solutions. -/
def data : V d →L[ℝ] V d :=
  ((r).get R ∘ₗ Ground.trace 0 ∘ₗ t.Y γ P h).toContinuousLinearMap

/-- Both comparison matrices are invertible. -/
def Moored : Prop := IsUnit (t.aim γ P β h R) ∧ IsUnit (t.data γ P β h R)

end

variable {t γ P β h R} {k : ℕ} [API] [Square.API]
variable (hp : Square.Packet γ P β h k R) (ht : t.Primed γ P h k)

local notation "B" => t.data γ P β h R
local notation "T" => t.aim γ P β h R

include ht

omit [Square.API] in
public theorem data_apply (x : V d) :
    B x = (r).get R ((t.Y γ P h x).pair 0) := by
  have lo : 1+1 ≤ k-100 := Nat.le_sub_of_add_le (le_trans (by decide) ht.firm.level)
  obtain ⟨_, hu⟩ := ((ht.uses.one x).tube.of_le lo).iso
  exact congrArg ((r).get R) ((Iso_class hu isOpen_univ).trace_eq (mem_univ _))

omit [Square.API] in
public theorem emit40 (x) : h.shop.Tube P 40 (t.emit x) :=
  ((ht.wired.wires (le_trans (by decide) ht.firm.level)
      ht.frozen.toBase.est.one).emit x).of_le (le_trans (by decide) ht.firm.level)

include hp

public theorem action_tie :
    (1 - (r).action R) * B = T * t.D1 γ P h := by
  ext x : 1
  have lo : 40 ≤ k - 100 := Nat.le_sub_of_add_le (le_trans (by decide) ht.firm.level)
  change B x - (r).action R (B x) = T (t.D1 γ P h x)
  rw [sub_eq_iff_eq_add', data_apply ht]
  have y := ht.uses.one x
  exact hp.facts.periodic (y.tube.of_le lo)
    (y.eqn.trans (zero_add _))

variable (hm : t.Moored γ P β h R)
include hm

public theorem zero_iff :
    t.D1 γ P h = 0 ↔ (r).action R = 1 := by
  rw [← hm.1.mul_right_eq_zero, ← action_tie hp ht, hm.2.mul_left_eq_zero, sub_eq_zero]
  exact eq_comm

public theorem square_tie (hb : β ≤ 0) (ha : t.D1 γ P h = 0) (x y : V d) :
    h.square γ P β R (B x) (B y) = -T (t.D2 γ P h x y) := by
  have an := (zero_iff hp ht hm).mp ha
  have mode (x) : (r).mode R (B x) = t.Y γ P h x := by
    rw [data_apply ht]
    have Z := ht.uses.one x
    have eqn := Z.eqn
    rw [ha, zero_apply, map_zero, add_zero] at eqn
    apply Eq.symm
    exact (hp.facts.neutral hb an).identify
      (Z.tube.of_le (Nat.le_sub_of_add_le (le_trans (by decide) ht.firm.level))) eqn
  rw [hp.facts.square, hp.facts.recoil, mode, mode]
  have lo : 40 ≤ k - 300 := Nat.le_sub_of_add_le (le_trans (by decide) ht.firm.level)
  have Z := ht.uses.two x y
  have eqn := hp.facts.periodic (Z.tube.of_le lo) Z.eqn
  rw [map_add, map_add, an] at eqn
  have eqn' := add_left_cancel (eqn.symm.trans (add_zero _).symm)
  exact eq_neg_of_add_eq_zero_left eqn'

public theorem armed (hb : β ≤ 0) (ha : t.D1 γ P h = 0)
    {n : ℕ} (hq : Armed n (t.D2 γ P h)) :
    Armed n (h.square γ P β R) := by
  refine hq.transfer B (-(T).toLinearMap) ?_ (square_tie hp ht hm hb ha)
  intro x y he
  let inv : V d →L[ℝ] V d := ↑(hm.1.unit⁻¹)
  have mul : inv * T = 1 := hm.1.unit.inv_mul
  have eq : T x = T y := neg_injective he
  have eq' : (inv * T) x = (inv * T) y := congrArg inv eq
  rw [mul] at eq'
  exact eq'

end Trim
end

/-!
## Positivity of brick pairing

On continuous periodic fields the brick pairing over a period
is positive definite. In particular for any finite-dimensional family
we can read all coefficients by pairing with members of the family.
-/

section
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground MeasureTheory
open scoped Matrix SmoothBranching.FastInstances

theorem brick_regular {a b : ℝ} (h : a < b) :
    closure (interior (brick a b)) = brick a b := by
  let e := (txCLE 3).toHomeomorph
  have eq : brick a b = e '' (Icc a b ×ˢ cube) := brick_image a b
  rw [eq, ← e.image_interior, ← e.image_closure,
    interior_prod_eq, closure_prod_eq, closure_interior_Icc h.ne,
    cube, interior_closedBall _ (by norm_num), _root_.closure_ball _ (by norm_num)]

variable {I : Type} [Fintype I] {k : ℕ}

theorem brickPair_self_zero {u : Ground (I → ℝ)} {a b : ℝ}
    (hab : a < b) (hc : u.Class k (Icc a b)) (hp : u.Per (Icc a b))
    (h : brickPair a b u u = 0) :
    EqOn u 0 (Icc a b) := by
  let f := fun z => u.uncurry z ⬝ᵥ u.uncurry z
  have hn : 0 ≤ f := fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have cf : ContinuousOn f (brick a b) := continuousOn_finsetSum _ fun i _ =>
    let c := continuousOn_pi.mp (u_cont hc) i
    c.mul c
  have hf := (integral_eq_zero_iff_of_nonneg hn (cf.integrableOn_compact (brick_compact a b))).mp h
  have hf0 := Measure.eqOn_of_ae_eq hf cf continuousOn_const (brick_regular hab).symm.subset
  intro t ht
  funext x
  obtain ⟨i,hi⟩ := exists_grid_cube x
  have hx : tx t (x + Micro.grid i) ∈ brick a b := ⟨by simpa, by simpa⟩
  have e : u.uncurry (tx t (x + Micro.grid i)) = 0 :=
    dotProduct_self_eq_zero.mp (hf0 hx)
  exact (hp t ht x i).symm.trans (by simpa [Ground.uncurry] using e)

theorem brick_dual {d : ℕ} (m : V d →ₗ[ℝ] Ground (I → ℝ)) (hinj : Function.Injective m)
    {P : ℝ} (hP : 0 < P)
    (hc : ∀ x, (m x).Class k (Icc 0 P))
    (hp : ∀ x, (m x).Per (Icc 0 P))
    (ht : ∀ x, Function.Periodic (m x) P)
    (ℓ : V d →ₗ[ℝ] ℝ) :
    ∃ y, ∀ x, brickPair 0 P (m y) (m x) = ℓ x := by
  let g : V d →ₗ[ℝ] Module.Dual ℝ (V d) := LinearMap.mk₂ ℝ (fun y x => brickForm 0 P (m y) (m x))
    (by intros; rw [map_add, map_add]; rfl) (by intros; rw [map_smul, map_smul]; rfl)
    (by intros; rw [map_add, map_add]) (by intros; rw [map_smul, map_smul])
  have eq y x : brickPair 0 P (m y) (m x) = g y x :=
    (brickForm_eq (hc y) (hc x)).symm
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y he
    have hz := brickPair_self_zero hP (hc y) (hp y)
      (by rw [eq, he]; rfl)
    apply hinj
    rw [map_zero]
    funext t
    obtain ⟨s,hs,e⟩ := (ht y).exists_mem_Ico hP t 0
    rw [zero_add] at hs
    exact e.trans (hz (Ico_subset_Icc_self hs))
  have rank : Module.finrank ℝ (V d) = Module.finrank ℝ (Module.Dual ℝ (V d)) := by
    rw [Subspace.dual_finrank_eq]
  obtain ⟨y,e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj ℓ
  exact ⟨y, fun x => by rw [eq, e]⟩

end

/-!
## A border adapted to a neutral packet

For rows we use dual combinations of the modes themselves (via brick
pairing). For columns we use periodic actuators obtained by fading in a
mode and taking the defect. The resulting periodic border has trivial kernel;
the seam identity sees the actuator coefficient and the readings then see
the kernel coordinates. Both obstruction transitions are initially identity.
-/

namespace Trim
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "H" => Phase (Ten ℝ)

variable {d k j γ : ℕ} {P β : ℝ} {h : Cell} {R : H →ₗ[ℝ] V d}

lemma emit_eq (t : Trim d) (e : V d →ₗ[ℝ] U)
    (he : ∀ i, t.col i = e (Pi.single i 1)) (x) :
    t.emit x = e x := by
  have exp : ∑ i, x i • (Pi.single i 1 : V d) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [emit, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, he,
    ← map_smul, ← map_sum, exp]

local notation "r" => h.ret γ P β
local notation "m" => Return.mode (r) R

variable [API] [Return.API] [Square.API]
variable (hp : Square.Packet γ P β h k R)
  (hb : β ≤ 0) (an : (h.ret γ P β).action R = 1)
  (lo : HubLevel j) (hi : j + 200 ≤ k)

include hp hb an

omit [Return.API] [API] in
lemma kernel {t : Trim d}
    (haim : t.aim γ P β h R = 1) (hr : ∀ x, t.read P (m x) = x) :
    (t.border P).NoKernel (machine γ h) h.shop P 32 := by
  intro w b hs
  have sol := hs.sol
  rw [zero_add] at sol
  have eq := hp.facts.seam (sol.mono (subset_univ _))
  have period : w.pair P = w.pair 0 := by simpa using pair_periodic hs.periodic 0
  rw [period, an] at eq
  have aim : t.aim γ P β h R b = 0 := add_left_cancel (eq.symm.trans (add_zero _).symm)
  have eb : b = 0 := by rw [haim] at aim; exact aim
  subst b
  rw [map_zero] at sol
  have mode := (hp.facts.neutral hb an).kernel_eq sol hs.periodic
  have read : t.read P w = 0 := hs.read
  rw [mode,hr] at read
  rw [read,map_zero] at mode
  exact ⟨mode,rfl⟩

include lo hi

public theorem exists_aligned [Machine.ColumnAPI]
    (hf : (h.ret γ P 0).Frozen (j - 20 : ℝ)) :
    ∃ t : Trim d, t.Primed γ P h j ∧ t.Moored γ P β h R ∧
      t.aim γ P β h R = 1 ∧ ∀ x, t.read P (m x) = x := by
  have hj : 100 ≤ j := le_trans (by decide) lo
  have hi₁ : j ≤ k-100 := by omega
  have l₂ : 2 ≤ k-100 := by omega

  have hp0 := hp.facts.neutral hb an
  have g := (hp.frozen.spectral.atGap hp.gap).frame hp.reads
  have get (x) : (r).get R ((m x).pair 0) = x := by
    rw [g.mode_pair]
    exact g.frames.left _
  have inj : Function.Injective m :=
    Function.LeftInverse.injective (g := fun u : U => (r).get R (u.pair 0)) get

  -- Choose dual combinations.
  choose b hb' using fun i : Fin d => brick_dual m inj hp.frozen.toBase.pos
    (fun x => ((hp0.mode x).cd l₂).mono (subset_univ _))
    (fun x t _ => (hp0.mode x).per t trivial) (fun x => (hp0.mode x).periodic)
    (LinearMap.proj i)

  -- Periodic actuators.
  let act := (machine γ h).column P ∘ₗ m
  have op (x) : (machine γ h).op (m x) = 0 := by
    funext t z
    exact (g.mode_global x _ _ (lt_add_one t)).eqn t
      (left_mem_Icc.mpr (lt_add_one t).le)
      (show z ∈ h.shop.out by rw [hp.firm.torus.out]; trivial)
  have kick (x) : h.shop.Tube P j (act x) ∧ (r).kick (act x) = (m x).pair 0 :=
    Machine.ColumnAPI.pass hp.firm hj (by omega)
      ((hp0.mode x).of_le (by omega)) (op x)

  let t : Trim d := ⟨fun i => m (b i), fun i => act (Pi.single i 1)⟩
  have hw : t.Wired h.shop P j :=
    ⟨fun i => (hp0.mode _).of_le hi₁, fun i => (kick _).1⟩
  have read (x) : t.read P (m x) = x := by
    have hc : Continuous (m x).uncurry := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (((hp0.mode x).cd l₂).at (show z 0 ∈ univ from trivial)).continuousAt
    exact funext fun i =>
      ((hw.wires hj hp.frozen.toBase.est.one).read hc i).trans (hb' i x)
  have aim : t.aim γ P β h R = 1 := by
    ext x : 1
    change (r).get R ((r).kick (t.emit x)) = x
    rw [emit_eq t act (fun _ => rfl), (kick _).2, get]
  have ht : t.Primed γ P h j :=
    ⟨(hp.facts.of_le lo (by omega)).firm, hf, hw, kernel hp hb an aim read⟩
  have data : t.data γ P β h R = 1 := by
    ext x : 1
    have ok : t.Holds γ P h j 0 x (m x) 0 :=
      ⟨(hp0.mode _).of_le hi₁, by rw [hp0.kernel, map_zero, zero_add], read _⟩
    have e : t.Y γ P h x = m x := congrArg Prod.fst (ht.uses.solve_eq hj ok)
    rw [data_apply ht, e, get]
    rfl
  exact ⟨t,ht, by rw [Moored, aim, data]; exact ⟨isUnit_one,isUnit_one⟩,aim,read⟩

end Trim

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization

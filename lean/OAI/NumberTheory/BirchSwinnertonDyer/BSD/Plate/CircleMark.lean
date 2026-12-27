module
public import OAI.NumberTheory.BirchSwinnertonDyer.System
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.Covers

/-!
## Marked circles

Spaces presented by a homotopy equivalence from the circle.
The induced loop will be used for degree-one evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Function _root_.Topology Topology ContinuousMap unitInterval
namespace BSD.Plate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure CircleMark (X : Type) [TopologicalSpace X] where
  equiv : Circle ≃ₕ X

open Real
namespace CircleMark

/-- Positive-direction circle loop traversed n times (negative allowed). -/
def turn (n : ℤ) : Path (1:Circle) 1 where
  toFun t := Circle.exp (n * (2 * π) * t)
  source' := by simp
  target' := by simp

theorem turn_apply (n : ℤ) (t) :
    turn n t = Circle.exp (n * (2 * π) * t) := rfl

theorem turn_zpow (n : ℤ) (t) : turn n t = turn 1 t ^ n := by
  simp only [turn_apply, Int.cast_one, one_mul]
  rw [mul_assoc, Circle.exp_intCast_mul]

private def sheet (n : ℤ) : Circle.exp ⁻¹' {1} :=
  ⟨_,Circle.exp_int_mul_two_pi n⟩

private theorem sheet_bij : Bijective sheet := by
  constructor
  · intro m n e
    have : (m:ℝ) = n := mul_right_cancel₀ (by positivity : 2 * π ≠ 0) (congrArg Subtype.val e)
    exact_mod_cast this
  · rintro ⟨x,hx⟩
    obtain ⟨n,rfl⟩ := Circle.exp_eq_one.mp hx
    exact ⟨n,rfl⟩

private theorem monodromy_turn (n m : ℤ) :
    Circle.isCoveringMap_exp.monodromy (.mk (turn n)) (sheet m) = sheet (m+n) := by
  let Γ : Path (sheet m : ℝ) (sheet (m+n) : ℝ) :=
    { toFun := fun t ↦ m * (2*π) + n * (2*π) * t
      source' := by simp [sheet]
      target' := by simp [sheet,add_mul] }
  apply Circle.isCoveringMap_exp.monodromy_eq_of_map_eq (.mk Γ)
  change PathQ.mk (Γ.map Circle.exp.continuous) =
    PathQ.mk ((turn n).cast (sheet m).2 (sheet (m+n)).2)
  congr 1
  ext t : 2
  change Circle.exp (m * (2*π) + _) = _
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul]
  rfl

private theorem monodromy_inj :
    Injective (fun γ : PathQ (1:Circle) 1 ↦ Circle.isCoveringMap_exp.monodromy γ (sheet 0)) := by
  intro γ δ h
  let cover := Circle.isCoveringMap_exp
  obtain ⟨Γ,hΓ⟩ := (cover.monodromy_eq_iff ..).mp h
  obtain ⟨Δ,hΔ⟩ := (cover.monodromy_eq_iff δ (sheet 0) _).mp rfl
  rw [Subsingleton.elim Γ Δ,hΔ] at hΓ
  have inj {x y a b : Circle} (hx : a = x) (hy : b = y) :
      Injective (fun p : PathQ x y ↦ p.cast hx hy) := by
    subst x y
    simp_rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact injective_id
  exact (inj _ _) hΓ.symm

theorem turn_bijective : Bijective (fun n ↦ PathQ.mk (turn n)) := by
  let f := fun γ : PathQ (1:Circle) 1 ↦ Circle.isCoveringMap_exp.monodromy γ (sheet 0)
  have hf : Injective f := monodromy_inj
  have w (n) : f (.mk (turn n)) = sheet n :=
    (monodromy_turn ..).trans (congrArg _ (zero_add _))
  refine ⟨fun m n e ↦ sheet_bij.injective ?_, fun γ ↦ ?_⟩
  · rw [← w, ← w]
    exact congrArg f e
  · obtain ⟨n,hn⟩ := sheet_bij.surjective (f γ)
    exact ⟨n,hf ((w n).trans hn)⟩

theorem turn_add (m n : ℤ) :
    PathQ.mk (turn (m+n)) = (PathQ.mk (turn m)).trans (.mk (turn n)) := by
  apply monodromy_inj
  dsimp only
  rw [IsCoveringMap.monodromy_trans_apply, monodromy_turn, monodromy_turn,
    monodromy_turn, zero_add, zero_add]


def circle : CircleMark Circle := ⟨.refl Circle⟩

variable (c : CircleMark X)

abbrev run : Circle → X := c.equiv.toFun

theorem continuous : Continuous c.run := c.equiv.toFun.continuous

abbrev base : X := c.run 1

/-- A loop in marked orientation. -/
def turnPath (n : ℤ) : Path c.base c.base :=
  (turn n).map c.continuous

theorem turnPath_apply (n : ℤ) (t) :
    c.turnPath n t = c.run (Circle.exp (n * (2 * π) * t)) := rfl

theorem turnPath_add (m n : ℤ) :
    PathQ.mk (c.turnPath (m+n)) = (PathQ.mk (c.turnPath m)).trans (.mk (c.turnPath n)) := by
  change (PathQ.mk (turn _)).push c.continuous = _
  rw [turn_add, PathQ.push_trans]
  rfl

include c in
theorem pathConnectedSpace : PathConnectedSpace X := by
  obtain ⟨H⟩ := c.equiv.right_inv
  exact ⟨⟨c.base⟩, fun x y ↦
    ⟨(H.evalAt x).symm.trans (((PathConnectedSpace.somePath _ _).map c.continuous).trans
      (H.evalAt y))⟩⟩

def map (e : X ≃ₜ Y) : CircleMark Y :=
  ⟨c.equiv.trans e.toHomotopyEquiv⟩

def copy (f : Circle → X) (hf : f = c.run) : CircleMark X :=
  ⟨{ c.equiv with
      toFun := ⟨f,hf.symm ▸ c.continuous⟩
      left_inv := by subst f; exact c.equiv.left_inv
      right_inv := by subst f; exact c.equiv.right_inv }⟩


/-- Annuli of arbitrary radii interval marked at radius `r`. -/
def annulus {s : Set ℝ} (p : s ⊆ Ioi 0) (k : Convex ℝ s) {r : ℝ} (hr : r ∈ s) :
    CircleMark {z : ℂ // ‖z‖ ∈ s} := by
  let A := {z : ℂ // ‖z‖ ∈ s}
  have w {a : ℝ} (ha : a ∈ s) (z : Circle) : ‖a • (z:ℂ)‖ = a := by
    rw [norm_smul, norm_of_nonneg (mem_Ioi.mp (p ha)).le, Circle.norm_coe, mul_one]
  let m (a : ℝ) (ha : a ∈ s) (z : Circle) : A :=
    ⟨a • (z:ℂ), by rw [w ha]; exact ha⟩
  have pos (x : A) : 0 < ‖x.val‖ := p x.2
  let g (x : A) : Circle := ⟨‖x.val‖⁻¹ • x.val, by
    change dist _ 0 = 1
    rw [dist_zero_right, norm_smul,
      norm_of_nonneg (inv_pos.mpr (pos x)).le, inv_mul_cancel₀ (pos x).ne']⟩
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ (fun x ↦ (pos x).ne')).smul continuous_subtype_val
  refine ⟨⟨⟨m r hr, by unfold m; fun_prop⟩, ⟨g,cg⟩, ?_, ?_⟩⟩
  · refine (show ∀ {f : C(Circle,Circle)}, f = ContinuousMap.id _ →
      f.Homotopic (ContinuousMap.id _) by rintro _ rfl; exact .refl _) ?_
    refine ContinuousMap.ext fun z ↦ Subtype.ext ?_
    change (g (m r hr z)).val = (z:ℂ)
    simp only [g,m,w hr]
    exact inv_smul_smul₀ (mem_Ioi.mp (p hr)).ne' _

  · let H (u : I × A) := m _ (k.add_smul_sub_mem hr u.2.prop u.1.prop) (g u.2)
    have cH : Continuous H :=
      (((continuous_const.add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((continuous_subtype_val.comp continuous_snd).norm.sub continuous_const))).smul
        (continuous_subtype_val.comp (cg.comp continuous_snd))).subtype_mk _)
    refine ⟨⟨⟨H,cH⟩, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩⟩
    · change (H (0,x)).val = (m _ hr (g x)).val
      simp [H,m]
    · change (H (1,x)).val = x.val
      simpa [H,m,g] using smul_inv_smul₀ (pos x).ne' x.val


theorem annulus_run {s : Set ℝ} (p : s ⊆ Ioi 0) (k : Convex ℝ s) {r : ℝ}
    (hr : r ∈ s) (z) : ((annulus p k hr).run z).val = r • (z:ℂ) := rfl

def puncturedDisk {r R : ℝ} (pos : 0 < r) (hr : r < R) :
    CircleMark ↥(Metric.ball (0:ℂ) R \ {0}) :=
  (annulus (s := Ioo 0 R) Ioo_subset_Ioi_self (convex_Ioo ..)
    (show r ∈ _ from ⟨pos,hr⟩)).map
    (Homeomorph.setCongr (s := {z : ℂ | ‖z‖ ∈ Ioo 0 R})
      (by ext; simp [Metric.mem_ball,and_comm]))

theorem puncturedDisk_run {r R : ℝ} (pos : 0 < r) (hr : r < R) (z) :
    ((puncturedDisk pos hr).run z).val = r • (z:ℂ) := rfl

def puncturedPlane : CircleMark {z : ℂ // z ≠ 0} :=
  ((annulus (s := Ioi 0) (subset_refl _) (convex_Ioi _)
    (show (1:ℝ) ∈ _ from (show (0:ℝ) < 1 from one_pos))).map
    (Homeomorph.setCongr (s := {z : ℂ | ‖z‖ ∈ Ioi 0}) (t := {z | z ≠ 0})
      (by ext; simp))).copy
    (fun z ↦ ⟨z, z.coe_ne_zero⟩)
    (funext fun z ↦ Subtype.ext (one_smul ℝ (z:ℂ)).symm)

def units : CircleMark ℂˣ :=
  (puncturedPlane.map unitsHomeomorphNeZero.symm).copy Circle.toUnits (by
    funext z
    exact unitsHomeomorphNeZero.injective
      (unitsHomeomorphNeZero.apply_symm_apply (puncturedPlane.run z)).symm)

theorem units_run (z) : (units.run z).val = z := rfl


theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PathQ.push_bijective (e : X ≃ₕ Y) (x y : X) :
    Bijective (fun γ : PathQ x y ↦ γ.push e.toFun.continuous) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  change Bijective (E.functor.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y))
  exact ⟨E.functor.map_injective, E.functor.map_surjective⟩

theorem turnPath_bijective : Bijective (fun n ↦ PathQ.mk (c.turnPath n)) :=
  (PathQ.push_bijective c.equiv 1 1).comp turn_bijective

def fundamentalGroup :
    Multiplicative ℤ ≃* FundamentalGroup X c.base where
  toEquiv := Equiv.ofBijective (fun n : Multiplicative ℤ ↦
    (PathQ.mk (c.turnPath n.toAdd) : FundamentalGroup X c.base)) c.turnPath_bijective
  map_mul' m n := by
    change PathQ.mk (c.turnPath (m.toAdd+n.toAdd)) = _
    rw [add_comm,turnPath_add]
    rfl

abbrev loop : FundamentalGroup X c.base := PathQ.mk (c.turnPath 1)

open Multiplicative

theorem fundamentalGroup_apply (n : ℤ) :
    c.fundamentalGroup (ofAdd n) = PathQ.mk (c.turnPath n) := rfl

theorem loop_zpow (n : ℤ) :
    c.loop ^ n = PathQ.mk (c.turnPath n) := by
  rw [← c.fundamentalGroup_apply,
    show c.loop = c.fundamentalGroup (ofAdd 1) from rfl, ← map_zpow]
  congr 1
  apply toAdd.injective
  simp

theorem loop_zpow_bijective : Bijective (fun n : ℤ ↦ c.loop ^ n) := by
  simp_rw [c.loop_zpow]
  exact c.turnPath_bijective

end CircleMark
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer

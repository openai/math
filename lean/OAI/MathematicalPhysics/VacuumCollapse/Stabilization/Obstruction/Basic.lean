module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopFloor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open Stabilization

/-!
# Regular supported fields, infinitesimal diffeomorphisms
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

variable {D : Set (V 3)} {r k : ℕ} {P : ℝ}
variable {u : Ground G} {w v : Ground X}

section

variable {E : Type} {f g : Ground E}

theorem ext_field (h : f.uncurry = g.uncurry) : f = g := by
  rw [← curry_uncurry f, h, curry_uncurry]

theorem periodic_iff : Function.Periodic f P ↔ advance P f = f :=
  ⟨fun h => funext h, fun h => congrFun h⟩

open SmoothBranching.Micro Stabilization.Branching.Micro in
theorem per_iff : f.Per univ ↔ ∀ k : Λ 3, Function.Periodic f.uncurry (tx 0 (grid k)) := by
  constructor
  · intro h k z
    rw [uncurry_apply, uncurry_apply, Pi.add_apply, tx_zero, add_zero, sp_add, sp_tx]
    exact h _ trivial _ k
  · intro h t _ x k
    simpa only [← tx_add, add_zero, uncurry_tx] using h k (tx t x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem class_iff : f.Class r univ ↔ ContDiff ℝ r f.uncurry :=
  ⟨fun h => contDiff_iff_contDiffAt.mpr fun _ => h.at trivial,
   fun h _ _ _ => h.contDiffAt⟩

theorem cd (hf : f.Class r univ) (k : ℕ) (hk : k ≤ r) {z : X} :
    ContDiffAt ℝ k f.uncurry z :=
  (hf.of_le hk).at trivial

theorem periodic_fderiv {F : X → E} {a} (h : Function.Periodic F a) :
    Function.Periodic (fderiv ℝ F) a := by
  intro z
  rw [← fderiv_comp_add_right, funext h]

theorem periodic_j1 {F : X → E} {a} (h : Function.Periodic F a) :
    Function.Periodic (WJ.j1 F) a := by
  intro z
  unfold WJ.j1 grad pd
  rw [periodic_fderiv h z, h z]

namespace Supported

theorem eqZero (h : Supported D r f) : EqOn f.uncurry 0 (sp ⁻¹' D) := fun _ hz => h.vanish _ hz

theorem of_le (h : Supported D r f) (hk : k ≤ r) : Supported D k f :=
  ⟨h.regular.of_le hk, h.per, h.vanish⟩

theorem zero : Supported D r (0 : Ground E) :=
  ⟨.zero, fun _ _ => .zero, fun _ _ _ => rfl⟩

theorem add (h : Supported D r f) (h' : Supported D r g) : Supported D r (f + g) :=
  ⟨h.regular.add h'.regular, fun t ht => (h.per t ht).add (h'.per t ht), fun t x hx => by
    rw [Pi.add_apply, Pi.add_apply, h.vanish t hx, h'.vanish t hx, Pi.zero_apply, zero_add]⟩

theorem smul (h : Supported D r f) (a : ℝ) : Supported D r (a • f) :=
  ⟨h.regular.smul a, fun t ht => (h.per t ht).const_smul a, fun t x hx => by
    rw [Pi.smul_apply, Pi.smul_apply, h.vanish t hx, Pi.zero_apply, smul_zero]⟩

theorem neg (h : Supported D r f) : Supported D r (-f) :=
  neg_one_smul ℝ f ▸ h.smul (-1)

theorem sub (h : Supported D r f) (h' : Supported D r g) : Supported D r (f - g) :=
  (sub_eq_add_neg f g).symm ▸ h.add h'.neg

end Supported

namespace Cycle

theorem of_le (h : Cycle P D r f) (hk : k ≤ r) : Cycle P D k f :=
  ⟨h.toSupported.of_le hk, h.periodic⟩

theorem zero : Cycle P D r (0 : Ground E) :=
  ⟨.zero, fun _ => rfl⟩

theorem add (h : Cycle P D r f) (h' : Cycle P D r g) : Cycle P D r (f + g) :=
  ⟨h.toSupported.add h'.toSupported, h.periodic.add h'.periodic⟩

theorem smul (h : Cycle P D r f) (a : ℝ) : Cycle P D r (a • f) :=
  ⟨h.toSupported.smul a, h.periodic.smul a⟩

theorem neg (h : Cycle P D r f) : Cycle P D r (-f) :=
  neg_one_smul ℝ f ▸ h.smul (-1)

theorem sub (h : Cycle P D r f) (h' : Cycle P D r g) : Cycle P D r (f - g) :=
  ⟨h.toSupported.sub h'.toSupported, h.periodic.sub h'.periodic⟩

end Cycle

end

theorem uncurry_pureGauge (u w) : (pureGauge u w).uncurry = drape .e u w :=
  uncurry_curry _

theorem pureGauge_smul (u) (a : ℝ) (w) :
    pureGauge u (a • w) = a • pureGauge u w :=
  funext fun _ => funext fun _ => drape_smul ..

theorem pureGauge_add (u) (hw : w.Class 1 univ) (hv : v.Class 1 univ) :
    pureGauge u (w + v) = pureGauge u w + pureGauge u v :=
  funext fun _ => funext fun _ =>
    drape_add _ u (hw.at trivial) (hv.at trivial)

theorem pureGauge_sub (u) (hw : w.Class 1 univ) (hv : v.Class 1 univ) :
    pureGauge u (w - v) = pureGauge u w - pureGauge u v :=
  funext fun _ => funext fun _ =>
    drape_sub _ u (hw.at trivial) (hv.at trivial)

theorem pureGauge_neg (u w) : pureGauge u (-w) = -pureGauge u w := by
  rw [← neg_one_smul ℝ w, pureGauge_smul, neg_one_smul]

theorem advance_pureGauge (hu : Function.Periodic u P) (w) :
    advance P (pureGauge u w) = pureGauge u (advance P w) := by
  apply ext_field
  rw [advance_uncurry, uncurry_pureGauge, uncurry_pureGauge]
  exact funext (drape_shift _ hu (fun _ => rfl))

theorem per_pureGauge (hu : u.Per univ) (hw : w.Per univ) :
    (pureGauge u w).Per univ := by
  rw [per_iff, uncurry_pureGauge]
  intro n z
  replace hu := per_iff.mp hu n
  replace hw := per_iff.mp hw n
  have hs : Function.Periodic (seam .e) (tx 0 (Micro.grid n)) := by
    intro y
    unfold seam Cyl.scaleLog
    rw [Pi.add_apply, tx_zero, add_zero]
  have hg : Function.Periodic (gland .e u) (tx 0 (Micro.grid n)) := by
    intro y
    unfold gland
    rw [hu y, hs y]
  unfold drape
  rw [hu z, hs z, periodic_j1 hg z, periodic_j1 hw z]

theorem class_pureGauge (hg : ∀ z, Reduced.Good (u.uncurry z))
    (hu : u.Class (r+1) univ) (hw : w.Class (r+1) univ) :
    (pureGauge u w).Class r univ := by
  intro t ht x
  rw [uncurry_pureGauge]
  refine drape_cd _ ?_ ?_ (hg _) <;> rw [← Nat.cast_add_one]
  · exact hu t ht x
  · exact hw t ht x

/-- Vacuum background for supported variations. -/
structure Background (P : ℝ) (D : Set (V 3)) (r : ℕ) (u : Ground G) : Prop where
  isOpen : IsOpen D
  regular : u.Class r univ
  per : u.Per univ
  periodic : Function.Periodic u P
  good (z) : Reduced.Good (u.uncurry z)
  vacuum {z} : sp z ∉ D → weft .e u z = 0

namespace Background

variable (hu : Background P D r u)
include hu

theorem of_le (hk : k ≤ r) : Background P D k u :=
  { hu with regular := hu.regular.of_le hk }

theorem nat_mul (m : ℕ) : Background (m * P) D r u :=
  { hu with periodic := hu.periodic.nat_mul m }

theorem close {z : X} (hz : z ∈ closure (sp ⁻¹' D)) :
    z ∈ closure (interior (sp ⁻¹' D)) := by
  rwa [(hu.isOpen.preimage continuous_sp).interior_eq]

theorem supported (hk : k + 1 ≤ r) (hw : Supported D (k+1) w) :
    Supported D k (pureGauge u w) := by
  refine ⟨class_pureGauge hu.good (hu.regular.of_le hk) hw.regular,
    per_pureGauge hu.per hw.per, fun t x hx => ?_⟩
  have hz : tx t x ∈ sp ⁻¹' D := by rwa [mem_preimage, sp_tx]
  exact (drape_congr _ (hu.close (subset_closure hz))
    (cd hu.regular 1 (by omega)) (cd hu.regular 1 (by omega)) (fun _ _ => rfl)
    (cd hw.regular 1 (by omega)) (b := 0) contDiffAt_const hw.eqZero).trans
      (drape_zero ..)

theorem cycle (hk : k + 1 ≤ r) (hw : Cycle P D (k+1) w) :
    Cycle P D k (pureGauge u w) := by
  refine ⟨hu.supported hk hw.toSupported, ?_⟩
  rw [periodic_iff, advance_pureGauge hu.periodic, periodic_iff.mp hw.periodic]

theorem dWeft_exterior (hr : 2 ≤ r) {h} (hh : Supported D 2 h)
    {z : X} (hz : z ∈ closure (sp ⁻¹' D)) : dWeft .e u h z = 0 :=
  (dWeft_congr _ (hu.close hz)
    (cd hu.regular 2 hr) (cd hu.regular 2 hr) (fun _ _ => rfl)
    (hh.regular.at trivial) (dv := 0) contDiffAt_const hh.eqZero).trans
    (dWeft_zero ..)

theorem linVacuum [GeometryAPI] (hr : 4 ≤ r) (hw : Supported D 4 w) :
    dWeft .e u (pureGauge u w) = 0 := by
  have h := (hu.supported (k := 3) hr hw).of_le (by decide : 2 ≤ 3)
  funext z
  by_cases hz : z ∈ closure (sp ⁻¹' D)
  · exact hu.dWeft_exterior (by omega) h hz
  rw [← mem_compl_iff, ← interior_compl] at hz
  exact drape_vacuum (subset_closure hz)
    (cd hu.regular 4 hr) (hw.regular.at trivial)
    (h.regular.at trivial) (hu.good _) (fun _ hx => hu.vacuum hx)
      (fun x _ => congrFun (uncurry_pureGauge u w) x)

end Background

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.KnitWeave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCollared

/-!
# Chamber changes of variables

Pointwise formulas for the field transports, including inverses for
data supported in the closed zone. In particular this applies on
both chamber radii used for exact solution: .12 for emissions and
.13 for overlapping zones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Storm EAlg Set Function
open scoped Matrix

namespace Knit

/-! ## Extensionality on chamber -/

theorem eq_of_zone {E : Type*} [Zero E] {f g : V 4 → E} {b : Bool} {r : ℝ}
    (hf : support f ⊆ zone b r) (hg : support g ⊆ zone b r)
    (h : ∀ y, rad (sp y) ≤ r → f (putAt b y) = g (putAt b y)) :
    f = g := by
  funext x
  by_cases hx : x ∈ zone b r
  · obtain ⟨y, hy, rfl⟩ := hx
    exact h y hy
  · rw [notMem_support.mp (mt (@hf x) hx), notMem_support.mp (mt (@hg x) hx)]

theorem eq_of_ball {E : Type*} [Zero E] {u v : Ground E} {r : ℝ}
    (pu : u.Per univ) (pv : v.Per univ)
    (hu : InBall r u) (hv : InBall r v)
    (h : ∀ y, rad (sp y) ≤ r → u.uncurry y = v.uncurry y) :
    u = v := by
  funext t x
  by_cases hx : x ∈ Ha.outer r
  · rw [hu t x hx, hv t x hx]
  · obtain ⟨k, hk⟩ := notMem_compl_iff.mp hx
    rw [← pu t (mem_univ _) x k, ← pv t (mem_univ _) x k, ← Ground.uncurry_tx u,
      ← Ground.uncurry_tx v]
    apply h
    rw [sp_tx]
    exact hk

/-! ## Real fields and any multiplier -/

section

variable (b : Bool) (M : V 4 → Mat 10 10) {r : ℝ}

theorem multiply_apply (f : Fabric) (x : V 4) : multiply M f x = M x *ᵥ f x := rfl

theorem support_multiply (f : Fabric) : support (multiply M f) ⊆ support f := by
  intro x hx e
  apply hx
  rw [multiply_apply, e, Matrix.mulVec_zero]

theorem windR_per (f : Fabric) : (windR b M f).Per univ :=
  sector_per _ _

theorem windR_inBall {f : Fabric} (hf : support f ⊆ zone b r) :
    InBall r (windR b M f) :=
  sector_inBall ((support_multiply M f).trans hf)

theorem unwindR_support {u : Ground (Ten ℝ)} (hu : InBall r u) :
    support (unwindR b M u) ⊆ zone b r :=
  (support_multiply M _).trans (sleeve_support b hu)

theorem windR_apply (f : Fabric) {y : V 4} (hy : rad (sp y) ≤ 0.14) :
    (windR b M f).uncurry y = M (putAt b y) *ᵥ f (putAt b y) := by
  rw [windR, LinearMap.comp_apply, Ground.uncurry_apply, sector_apply _ _ _ hy,
    tx_sp, multiply_apply]

theorem unwindR_apply (u : Ground (Ten ℝ)) {y : V 4} (hy : rad (sp y) ≤ 0.14) :
    unwindR b M u (putAt b y) = M (putAt b y) *ᵥ u.uncurry y := by
  rw [unwindR, LinearMap.comp_apply, multiply_apply, sleeve_apply _ _ hy]

/-- Invertible multipliers on the zone. -/
def Reverses (M' : V 4 → Mat 10 10) (r : ℝ) : Prop :=
  ∀ y, rad (sp y) ≤ r → M' (putAt b y) * M (putAt b y) = 1

variable {b M} {M' : V 4 → Mat 10 10}

theorem Reverses.unwindR_windR (h : Reverses b M M' r) (hr : r ≤ 0.14)
    {f : Fabric} (hf : support f ⊆ zone b r) :
    unwindR b M' (windR b M f) = f := by
  refine eq_of_zone (unwindR_support _ _ (windR_inBall _ _ hf)) hf fun y hy => ?_
  rw [unwindR_apply _ _ _ (hy.trans hr), windR_apply _ _ _ (hy.trans hr),
    Matrix.mulVec_mulVec, h y hy, Matrix.one_mulVec]

theorem Reverses.windR_unwindR (h : Reverses b M M' r) (hr : r ≤ 0.14)
    {u : Ground (Ten ℝ)} (pu : u.Per univ) (hu : InBall r u) :
    windR b M (unwindR b M' u) = u := by
  refine eq_of_ball (windR_per _ _ _) pu (windR_inBall _ _ (unwindR_support _ _ hu)) hu ?_
  intro y hy
  rw [windR_apply _ _ _ (hy.trans hr), unwindR_apply _ _ _ (hy.trans hr),
    Matrix.mulVec_mulVec, mul_eq_one_comm.mp (h y hy), Matrix.one_mulVec]

end

/-! ## Both components -/

section
variable (b : Bool) (M : V 4 → Mat 10 10) {r : ℝ}

theorem wind_eq (f : Fin 2 → Fabric) :
    wind b M f = spin (fun i => windR b M (f i)) := rfl

theorem unwind_eq (u : Ground (Ten ℂ)) (i : Fin 2) :
    unwind b M u i = unwindR b M (spin.symm u i) := rfl

theorem wind_per (f : Fin 2 → Fabric) : (wind b M f).Per univ := by
  rw [wind_eq, spin_per_iff]
  exact fun i => windR_per _ _ _

theorem wind_inBall {f : Fin 2 → Fabric} (hf : ∀ i, support (f i) ⊆ zone b r) :
    InBall r (wind b M f) := by
  rw [wind_eq, spin_inBall_iff]
  exact fun i => windR_inBall _ _ (hf i)

theorem unwind_support {u : Ground (Ten ℂ)} (hu : InBall r u) (i : Fin 2) :
    support (unwind b M u i) ⊆ zone b r :=
  unwindR_support b M (spin_symm_inBall hu i)

variable {b M} {M' : V 4 → Mat 10 10}

theorem Reverses.unwind_wind (h : Reverses b M M' r) (hr : r ≤ 0.14)
    {f : Fin 2 → Fabric} (hf : ∀ i, support (f i) ⊆ zone b r) :
    unwind b M' (wind b M f) = f := by
  funext i
  rw [unwind_eq, wind_eq, spin.symm_apply_apply, h.unwindR_windR hr (hf i)]

theorem Reverses.wind_unwind (h : Reverses b M M' r) (hr : r ≤ 0.14)
    {u : Ground (Ten ℂ)} (pu : u.Per univ) (hu : InBall r u) :
    wind b M (unwind b M' u) = u := by
  apply spin.symm.injective
  rw [wind_eq, spin.symm_apply_apply]
  exact funext fun i => h.windR_unwindR hr (spin_symm_per pu i) (spin_symm_inBall hu i)

end

/-! ## Formulas for chart multipliers -/

theorem windR_thread (b : Bool) (M : V 4 → Mat 10 10) (f : Fabric)
    {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    (windR b (thread b M) f).uncurry y = M y *ᵥ f (putAt b y) := by
  rw [windR_apply _ _ _ (hy.trans (by norm_num)), thread_apply _ _ (hy.trans (by norm_num))]

theorem unwindR_thread (b : Bool) (M : V 4 → Mat 10 10) (u : Ground (Ten ℝ))
    {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    unwindR b (thread b M) u (putAt b y) = M y *ᵥ u.uncurry y := by
  rw [unwindR_apply _ _ _ (hy.trans (by norm_num)), thread_apply _ _ (hy.trans (by norm_num))]

theorem uncurry_spin (u : Fin 2 → Ground (Ten ℝ)) (y : V 4) (j : SymIx) :
    (spin u).uncurry y j = ⟨(u 0).uncurry y j, (u 1).uncurry y j⟩ :=
  spin_apply _ _ _ _

theorem wind_thread (b : Bool) (M : V 4 → Mat 10 10) (f : Fin 2 → Fabric)
    {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    (wind b (thread b M) f).uncurry y =
      fun j => ⟨(M y *ᵥ f 0 (putAt b y)) j, (M y *ᵥ f 1 (putAt b y)) j⟩ := by
  funext j
  rw [wind_eq, uncurry_spin, windR_thread _ _ _ hy, windR_thread _ _ _ hy]

end Knit

open Knit

variable (b : Bool) (g : Fabric) {r : ℝ}

theorem feedR_apply (f : Fabric) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    (feedR b g f).uncurry y = outM b g y *ᵥ f (putAt b y) :=
  windR_thread _ _ _ hy

theorem unfeedR_apply (u : Ground (Ten ℝ)) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    unfeedR b g u (putAt b y) = (outM b g y)⁻¹ *ᵥ u.uncurry y :=
  unwindR_thread _ (fun y => (outM b g y)⁻¹) _ hy

theorem feed_apply (f : Fin 2 → Fabric) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    (feed b g f).uncurry y = fun j =>
      ⟨(outM b g y *ᵥ f 0 (putAt b y)) j, (outM b g y *ᵥ f 1 (putAt b y)) j⟩ :=
  wind_thread _ _ _ hy

theorem unfeed_apply (u : Ground (Ten ℂ)) (i : Fin 2) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    unfeed b g u i (putAt b y) = (outM b g y)⁻¹ *ᵥ (spin.symm u i).uncurry y :=
  unfeedR_apply _ _ _ hy

theorem feed_per (f : Fin 2 → Fabric) : (feed b g f).Per univ :=
  wind_per _ _ _

theorem feed_inBall {b} (g : Fabric) {f : Fin 2 → Fabric}
    (hf : ∀ i, support (f i) ⊆ zone b r) : InBall r (feed b g f) :=
  wind_inBall _ _ hf

theorem unfeed_support {u : Ground (Ten ℂ)} (hu : InBall r u) (i : Fin 2) :
    support (unfeed b g u i) ⊆ zone b r :=
  unwind_support _ _ hu _

theorem coatR_apply (f : Fabric) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    (coatR b g f).uncurry y = outL b g y *ᵥ f (putAt b y) :=
  windR_thread _ _ _ hy

theorem uncoatR_apply (u : Ground (Ten ℝ)) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    uncoatR b g u (putAt b y) = (outL b g y)⁻¹ *ᵥ u.uncurry y :=
  unwindR_thread _ (fun y => (outL b g y)⁻¹) _ hy

theorem coat_apply (f : Fin 2 → Fabric) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    (coat b g f).uncurry y = fun j =>
      ⟨(outL b g y *ᵥ f 0 (putAt b y)) j, (outL b g y *ᵥ f 1 (putAt b y)) j⟩ :=
  wind_thread _ _ _ hy

theorem uncoat_apply (u : Ground (Ten ℂ)) (i : Fin 2) {y : V 4} (hy : rad (sp y) ≤ 0.138) :
    uncoat b g u i (putAt b y) = (outL b g y)⁻¹ *ᵥ (spin.symm u i).uncurry y :=
  uncoatR_apply _ _ _ hy

theorem coat_per (f : Fin 2 → Fabric) : (coat b g f).Per univ :=
  wind_per _ _ _

theorem coat_inBall {b} (g : Fabric) {f : Fin 2 → Fabric}
    (hf : ∀ i, support (f i) ⊆ zone b r) : InBall r (coat b g f) :=
  wind_inBall _ _ hf

theorem uncoat_support {u : Ground (Ten ℂ)} (hu : InBall r u) (i : Fin 2) :
    support (uncoat b g u i) ⊆ zone b r :=
  unwind_support _ _ hu _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

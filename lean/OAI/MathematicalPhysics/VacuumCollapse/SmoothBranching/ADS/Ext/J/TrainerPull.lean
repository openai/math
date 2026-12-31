module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerMovement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Pull and descent for stationary germs

* `cargo` is the scaled pull, including the change of metric units.
* Transfer of symmetry, reversal, shifts and vacuum.
* Descent from a rig through its Cartesian map (for arbitrary mask).
  Use exact deck invariance for independence of choice; use the
  reader for liftability. Price comparisons are in either direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra Set Filter T.Glide
open scoped Matrix

local notation "Jac" => T.Glide.jac
local notation "Mat" => KMat 4 4

variable [Zoom] {L : K} {g h : Metric} {φ : K4 → K4} {y : K4} {w : ℝ}

namespace Trainer

def cargo (L : K) (g : Metric) (φ : K4 → K4) : Metric := (L^2)⁻¹ • T.Glide.pull g φ

/-! ## Matrix conjugations -/

def twist (D A : Mat) := Dᵀ * A * D

section

variable (A B C D : Mat)

theorem twist_twist : twist D (twist B A) = twist (B * D) A := by simp [twist, mul_assoc]

theorem twist_one : twist 1 A = A := by simp [twist]

theorem twist_smul (c : K) : twist D (c • A) = c • twist D A := by simp [twist]

theorem twist_add : twist D (A + B) = twist D A + twist D B := by simp [twist, mul_add, add_mul]

theorem twist_sub : twist D (A - B) = twist D A - twist D B := by simp [twist, mul_sub, sub_mul]

theorem twist_symm {A D : Mat} (h : A.IsSymm) : (twist D A).IsSymm := by
  simp [Matrix.IsSymm, twist, h.eq, mul_assoc]

theorem twist_inj {D : Mat} (h : D.det ≠ 0) : Function.Injective (twist D) :=
  Function.LeftInverse.injective (g := twist D⁻¹) fun _ => by
    rw [twist_twist, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), twist_one]

end

theorem cargo_apply (L : K) (g : Metric) (φ : K4 → K4) (y : K4) :
    cargo L g φ y = (L^2)⁻¹ • twist (Jac φ y) (g (φ y)) := rfl

def reflectMat : Mat := Matrix.diagonal revWeight

theorem revF_eq_twist (g : Metric) (y : K4) :
    revF g y = twist reflectMat (g (rev y)) := by
  ext
  simp [revF, twist, reflectMat]
  ring

/-! ## Affine change lemmas -/

structure Affine (D : Mat) (f : K4 → K4) : Prop where
  form : ∃ v, f = fun x => v + D *ᵥ x

namespace Affine
variable {D : Mat} {f : K4 → K4}

theorem shift (v : K4) : Affine 1 (· + v) :=
  ⟨v, funext fun x => by simp [add_comm]⟩

theorem linear (h : ∀ x, D *ᵥ x = f x) : Affine D f :=
  ⟨0, funext fun x => by rw [zero_add, h]⟩

theorem reversal : Affine reflectMat rev := by
  apply linear
  intro x
  ext i
  rw [reflectMat, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [revWeight, rev]

theorem jacobian (h : Affine D f) : Jac f y = D := by
  obtain ⟨v,rfl⟩ := h.form
  exact jac_affine ..

theorem hol (h : Affine D f) : HolAt f y := by
  obtain ⟨v,rfl⟩ := h.form
  apply (HolAt.const _).add
  exact HolAt.id.linear (Matrix.mulVecLin D)

variable [AxK.Theory]

theorem tumble (t z : K) : Affine (AxK.rotM z) (AxK.shiftT t ∘ AxK.rot z) :=
  ⟨t • AxK.dt, funext fun x => by
    rw [Function.comp_apply, AxK.rotM_mulVec, AxK.shiftT_eq_add_smul, add_comm]⟩

theorem axialRev : Affine AxK.revM AxK.rev := linear AxK.revM_mulVec

end Affine

section
variable [ArcTheory]
variable {A B : Mat} {f k : K4 → K4}

/-- Equivariance at two points passes to the Jacobian. Used for reversal,
slides (including Cartesian rotation and shift), and deck transformations. -/
theorem jac_equiv (h : HolAt φ y) (h' : HolAt φ (f y))
    (ha : Affine A f) (hb : Affine B k)
    (he : ∀ᶠ x in nhdsZ y, φ (f x) = k (φ x)) :
    Jac φ (f y) * A = B * Jac φ y := by
  have t : Jac (φ ∘ f) y = Jac (k ∘ φ) y := jac_congr he
  rw [jac_comp h' ha.hol, jac_comp hb.hol h, ha.jacobian, hb.jacobian] at t
  exact t

theorem cargo_equiv (h : HolAt φ y) (h' : HolAt φ (f y))
    (ha : Affine A f) (hb : Affine B k)
    (he : ∀ᶠ x in nhdsZ y, φ (f x) = k (φ x)) :
    twist A (cargo L g φ (f y)) =
      (L^2)⁻¹ • twist (Jac φ y) (twist B (g (k (φ y)))) := by
  have e : φ (f y) = k (φ y) := by
    obtain ⟨_, r⟩ := he
    exact r mem_disc_self
  rw [cargo_apply, twist_smul, twist_twist, jac_equiv h h' ha hb he, twist_twist, e]

end

private theorem twist_orthogonal {A B D : Mat} (h : Dᵀ * D = 1) :
    twist D A = B ↔ A = D * B * Dᵀ := by
  have h' : D * Dᵀ = 1 := mul_eq_one_comm.mp h
  have e : D * B * Dᵀ = twist Dᵀ B := by simp [twist]
  rw [e]
  constructor
  · intro he
    rw [← he, twist_twist, h', twist_one]
  · intro he
    rw [he, twist_twist, h, twist_one]

section
variable [AxK.Theory] {x : K4}

theorem twist_axialRev :
    twist AxK.revM (g (AxK.rev x)) = g x ↔ AxK.ReversibleAt g x := by
  rw [twist_orthogonal (by rw [AxK.transpose_revM, AxK.revM_mul_self]), AxK.transpose_revM]
  rfl

private theorem orth (z : K) : (AxK.rotM z)ᵀ * AxK.rotM z = 1 := by
  rw [AxK.transpose_rotM, ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero]

theorem twist_tumble {t z : K} (h : AxK.ToricAt g x)
    (k : AxK.ToricAt g (AxK.shiftT t (AxK.rot z x))) :
    twist (AxK.rotM z) (g (AxK.shiftT t (AxK.rot z x))) = g x := by
  rw [twist_orthogonal (orth z), ← k.time (-t), ← AxK.shiftT_add,
    neg_add_cancel, AxK.shiftT_zero, h.axial]

theorem toric_tumble
    (h : ∀ t z, twist (AxK.rotM z) (g (AxK.shiftT t (AxK.rot z x))) = g x) :
    AxK.ToricAt g x :=
  ⟨fun t => by simpa only [AxK.rotM_zero, AxK.rot_zero, twist_one] using h t 0,
   fun z => by simpa only [AxK.shiftT_zero, twist_orthogonal (orth z)] using h 0 z⟩

end

/-! ## Stationary tensors -/

structure Rig (w : ℝ) (g : Metric) : Prop where
  symm : ∀ y ∈ sleeve w, (g y).IsSymm
  shift : ∀ y ∈ sleeve w, ∀ a u i, IntK i → g (y + shift4 a u i) = g y
  rev : ∀ y ∈ sleeve w, revF g y = g y

theorem Rig.mono (k : Rig w g) {v} (l : w ≤ v) : Rig v g :=
  ⟨fun y hy => k.symm y (sleeve_sub l hy),
   fun y hy => k.shift y (sleeve_sub l hy),
   fun y hy => k.rev y (sleeve_sub l hy)⟩

theorem Rig.add (k : Rig w g) (k' : Rig w h) : Rig w (g + h) where
  symm _ hy := (k.symm _ hy).add (k'.symm _ hy)
  shift _ hy a u i hi := congrArg₂ (· + ·) (k.shift _ hy a u i hi) (k'.shift _ hy a u i hi)
  rev _ hy := by
    rw [revF_eq_twist, Pi.add_apply, twist_add, ← revF_eq_twist, ← revF_eq_twist,
      k.rev _ hy, k'.rev _ hy]
    rfl

theorem Rig.sub (k : Rig w g) (k' : Rig w h) : Rig w (g - h) where
  symm _ hy := (k.symm _ hy).sub (k'.symm _ hy)
  shift _ hy a u i hi := congrArg₂ (· - ·) (k.shift _ hy a u i hi) (k'.shift _ hy a u i hi)
  rev _ hy := by
    rw [revF_eq_twist, Pi.sub_apply, twist_sub, ← revF_eq_twist, ← revF_eq_twist,
      k.rev _ hy, k'.rev _ hy]
    rfl

theorem Rig.congr (k : Rig w g) (e : EqOn g h (sleeve w)) : Rig w h where
  symm _ hy := e hy ▸ k.symm _ hy
  shift _ hy _ _ _ hi := by rw [← e (sleeve_shift4 hy ..), k.shift _ hy _ _ _ hi, e hy]
  rev _ hy := by
    rw [revF_eq_twist, ← e (sleeve_rev hy), ← revF_eq_twist, k.rev _ hy, e hy]

structure World (U : Set K4) (g : Metric) : Prop where
  symm : ∀ x ∈ U, (g x).IsSymm
  toric : ∀ x ∈ U, AxK.ToricAt g x
  rev : ∀ x ∈ U, AxK.ReversibleAt g x

structure Equivariant (w : ℝ) (φ : K4 → K4) : Prop where
  shift : ∀ a u i, IntK i → ∃ t z, ∀ y ∈ sleeve w,
    φ (y + shift4 a u i) = AxK.shiftT t (AxK.rot z (φ y))
  rev : ∀ y ∈ sleeve w, φ (rev y) = AxK.rev (φ y)

theorem World.rig [ArcTheory] [AxK.Theory] {U} (k : World U g)
    (ha : ∀ y ∈ sleeve w, HolAt φ y)
    (he : Equivariant w φ) (hm : MapsTo φ (sleeve w) U) :
    Rig w (cargo L g φ) where
  symm _ hy := by rw [cargo_apply]; exact (twist_symm (k.symm _ (hm hy))).smul _
  shift y hy a u i hi := by
    obtain ⟨t,z,e⟩ := he.shift a u i hi
    have hy' := sleeve_shift4 hy a u i
    have htor := k.toric _ (hm hy')
    rw [e _ hy] at htor
    refine (twist_one _).symm.trans ?_
    rw [cargo_equiv (ha _ hy) (ha _ hy') (Affine.shift _) (Affine.tumble t z)
      ((sleeve_eventually hy).mono e),
      Function.comp_apply, twist_tumble (k.toric _ (hm hy)) htor, cargo_apply]
  rev _ hy := by
    rw [revF_eq_twist, cargo_equiv (ha _ hy) (ha _ (sleeve_rev hy))
      Affine.reversal Affine.axialRev ((sleeve_eventually hy).mono he.rev),
      twist_axialRev.mpr (k.rev _ (hm hy)), cargo_apply]

theorem Rig.cargo [ArcTheory] (k : Rig w g)
    (ha : ∀ y ∈ sleeve w, HolAt φ y) (hm : MapsTo φ (sleeve w) (sleeve w))
    (hs : ∀ y ∈ sleeve w, ∀ a u i, IntK i →
      φ (y + shift4 a u i) = φ y + shift4 a u i)
    (hr : ∀ y ∈ sleeve w, φ (J.rev y) = J.rev (φ y)) :
    Rig w (Trainer.cargo L g φ) where
  symm _ hy := by rw [cargo_apply]; exact (twist_symm (k.symm _ (hm hy))).smul _
  shift _ hy a u i hi := by
    have e := Affine.shift (shift4 a u i)
    refine (twist_one _).symm.trans ?_
    rw [cargo_equiv (ha _ hy) (ha _ (sleeve_shift4 hy ..)) e e
      ((sleeve_eventually hy).mono fun _ hx => hs _ hx _ _ _ hi),
      twist_one, k.shift _ (hm hy) _ _ _ hi, cargo_apply]
  rev _ hy := by
    rw [revF_eq_twist, cargo_equiv (ha _ hy) (ha _ (sleeve_rev hy))
      Affine.reversal Affine.reversal ((sleeve_eventually hy).mono hr),
      ← revF_eq_twist, k.rev _ (hm hy), cargo_apply]

theorem cargo_add : cargo L (g + h) φ = cargo L g φ + cargo L h φ := by
  funext y
  simp [cargo_apply, twist_add]

theorem cargo_sub : cargo L (g - h) φ = cargo L g φ - cargo L h φ := by
  funext y
  simp [cargo_apply, twist_sub, smul_sub]

theorem cargo_one : cargo 1 g φ = T.Glide.pull g φ := by simp [cargo]

theorem cargo_comp [ArcTheory] {ψ} (hf : HolAt φ (ψ y)) (hg : HolAt ψ y) :
    cargo L g (φ ∘ ψ) y = T.Glide.pull (cargo L g φ) ψ y := by
  simp [cargo, pull_comp g hf hg]
  simp [T.Glide.pull]

theorem cargo_det (d : (cargo L g φ y).det ≠ 0) :
    (g (φ y)).det ≠ 0 ∧ (Jac φ y).det ≠ 0 := by
  rw [cargo_apply, twist, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul] at d
  have j := right_ne_zero_of_mul d
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul j), right_ne_zero_of_mul j⟩

def unload (L : K) (φ : K4 → K4) (g : Metric) (y : K4) : Mat :=
  L ^ 2 • twist (Jac φ y)⁻¹ (g y)

theorem cargo_iff (l : L ≠ 0) (d : (Jac φ y).det ≠ 0) :
    cargo L g φ y = h y ↔ g (φ y) = unload L φ h y := by
  rw [cargo_apply, unload]
  constructor
  · intro e
    rw [← e, twist_smul, smul_inv_smul₀ (pow_ne_zero _ l), twist_twist,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d), twist_one]
  · intro e
    rw [e, twist_smul, inv_smul_smul₀ (pow_ne_zero _ l), twist_twist,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d), twist_one]

theorem cargo_adapted [ArcTheory] [TransferTheory] [FilterTheory]
    {r : ℝ} {U V} (hr : 0 ≤ r) (hw : WideZ U) (ha : Adapted r V g)
    (hb : ShiftRate w U φ) (hm : MapsTo φ U V) :
    Adapted (w+r) U (cargo L g φ) := by
  have j := (hb.toAdapted.jac hw).mono (show w ≤ w+r by linarith)
  exact (Adapted.const _).smul ((j.transpose.mul (ha.comp_shift hb hm hr)).mul j)

/-! ## Ricci residual -/

def residual (Λ : K) (g : Metric) (x : K4) := EE.Spot.ricci g x - Λ • g x

section
variable [Cal.ZoomTheory]

theorem residual_congr {Λ} (a : HolAt g y) (e : g =ᶠ[nhdsZ y] h) :
    residual Λ g y = residual Λ h y := by
  change g =ᶠ[Cal.hood y] h at e
  have k := Cal.niceM_zoom.mpr a
  simp only [residual, EE.Spot.ricci, Cal.hood_self e,
    EE.Spot.dm_congr k e, EE.Spot.ddm_congr k e]

omit [Cal.ZoomTheory] in
private theorem pull_eq : EE.Spot.pull φ g = T.Glide.pull g φ := by
  funext y
  simp [EE.Spot.pull, EE.Spot.jac_self]
  rfl

variable [EE.Theory]

theorem cargo_residual (l : L ≠ 0) (a : HolAt g (φ y))
    (s : ∀ᶠ x in nhdsZ (φ y), (g x).IsSymm)
    (h : HolAt φ y) (d : (cargo L g φ y).det ≠ 0) (Λ : K) :
    residual (L^2 * Λ) (cargo L g φ) y =
      twist (Jac φ y) (residual Λ g (φ y)) := by
  have c : EE.Spot.IsChartAt φ y := ⟨Cal.niceV_zoom.mpr h, (cargo_det d).2⟩
  have m : EE.Spot.IsMetricAt g (φ y) := ⟨Cal.niceM_zoom.mpr a, s, (cargo_det d).1⟩
  have eq : EE.Spot.ricci (cargo L g φ) y = twist (Jac φ y) (EE.Spot.ricci g (φ y)) := by
    rw [cargo, ← pull_eq]
    refine (EE.Spot.ricci_smul (inv_ne_zero (pow_ne_zero _ l)) (m.pull c).nice).trans ?_
    rw [c.ricci_pull m, pull_eq]
    rfl
  rw [residual, eq, cargo_apply, smul_smul, residual, twist_sub, twist_smul]
  rw [mul_comm _ Λ, mul_inv_cancel_right₀ (pow_ne_zero _ l)]

theorem cargo_vac (l : L ≠ 0) (a : HolAt g (φ y))
    (s : ∀ᶠ x in nhdsZ (φ y), (g x).IsSymm)
    (h : HolAt φ y) (d : (cargo L g φ y).det ≠ 0) {Λ : K} :
    residual (L^2 * Λ) (cargo L g φ) y = 0 ↔ residual Λ g (φ y) = 0 := by
  rw [cargo_residual l a s h d, ← (twist_inj (cargo_det d).2).eq_iff
    (a := residual Λ g (φ y))]
  simp [twist]

end

end Trainer

/-! ## Both directions on a pilot -/

open Trainer

namespace Anchor.Rack.Depot
variable [Request] [Design] [Forecast]
variable {b : Rack} {m : Mask} (k : b.Depot m w)
include k

theorem len : b.spine.len ≠ 0 := k.valid.spine.len.pos.ne'

theorem wideZone : WideZ (b.Z w) := ⟨_, fun _ => k.collar.disc_cinch⟩

theorem zone_eventually {x} (hx : x ∈ b.Z w) : ∀ᶠ z in nhdsZ x, z ∈ b.Z w :=
  mem_of_superset (disc_mem_nhdsZ _) (k.collar.disc_cinch hx)

theorem equivariant : Equivariant w (b.via m) where
  shift a u i hi := ⟨_, _, fun _ hy => k.via_shift hy a u i hi⟩
  rev _ := k.via_rev

variable [ArcTheory]

theorem into_rig [AxK.Theory] (hg : World (b.Z w) g) :
    Rig w (b.importMetric m g) :=
  hg.rig (fun _ hy => k.via_rate.atZ hy) k.equivariant k.via_into

theorem unload_eq (hy : y ∈ sleeve w) :
    g (b.via m y) = unload b.spine.len (b.via m) (b.importMetric m g) y :=
  (cargo_iff k.len (k.via_info hy).1).mp rfl

private theorem transport {A B : Mat} {f t : K4 → K4} (hy : y ∈ sleeve w)
    (hf : f y ∈ sleeve w) (ha : Affine A f) (hb : Affine B t)
    (he : ∀ z ∈ sleeve w, b.via m (f z) = t (b.via m z))
    (eq : twist A (b.importMetric m g (f y)) = b.importMetric m g y) :
    twist B (g (t (b.via m y))) = g (b.via m y) := by
  change twist A (cargo _ _ _ _) = cargo _ _ _ _ at eq
  rw [cargo_equiv (k.via_rate.atZ hy) (k.via_rate.atZ hf) ha hb
    ((sleeve_eventually hy).mono he), cargo_apply] at eq
  apply twist_inj (k.via_info hy).1
  exact smul_right_injective _ (inv_ne_zero (pow_ne_zero _ k.len)) eq

theorem into_world [AxK.Theory] (r : Rig w (b.importMetric m g)) :
    World (b.Z w) g where
  symm x hx := by
    obtain ⟨y,hy,rfl⟩ := k.onto hx
    rw [k.unload_eq (g := g) hy, unload]
    exact (twist_symm (r.symm _ hy)).smul _
  toric x hx := by
    obtain ⟨y,hy,rfl⟩ := k.onto hx
    apply toric_tumble
    intro t z
    have tr : Turn 0 := by rw [Turn, zero_div]; exact IntK.zero
    obtain ⟨a,u,i,hi,e⟩ := k.shift_exists (d := ![t, z, 0, 0]) rfl tr
    apply k.transport hy (sleeve_shift4 hy a u i) (Affine.shift _) (Affine.tumble _ _)
    · intro v hv
      have vs := k.via_shift hv a u i hi
      rw [e] at vs
      exact vs
    · rw [twist_one]; exact r.shift _ hy _ _ _ hi
  rev x hx := by
    obtain ⟨y,hy,rfl⟩ := k.onto hx
    exact twist_axialRev.mp (k.transport hy (sleeve_rev hy)
      Affine.reversal Affine.axialRev (fun _ => k.via_rev)
      (by rw [← revF_eq_twist]; exact r.rev _ hy))

/-- A matching rig vacuum yields the Cartesian patch. -/
theorem patch [AxK.Theory] [Cal.ZoomTheory] [EE.Theory] {u : ℝ} {Λ : K}
    (rate : Rate u (b.Z w) g)
    (e : EqOn (b.importMetric m g) h (sleeve w))
    (r : Rig w h) (d : ∀ y ∈ sleeve w, (h y).det ≠ 0)
    (v : ∀ y ∈ sleeve w, residual (b.spine.len^2 * Λ) h y = 0) :
    Patch u (b.Z w) Λ g := by
  have a := k.into_world (r.congr e.symm)
  refine ⟨rate, a.symm, a.toric, a.rev, ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := k.onto hx
  have hol := rate.atZ hx
  have chart := k.via_rate.atZ hy
  have det : (b.importMetric m g y).det ≠ 0 := by rw [e hy]; exact d _ hy
  apply sub_eq_zero.mp
  apply (cargo_vac k.len hol ((k.zone_eventually hx).mono a.symm) chart det).mp
  refine (residual_congr ?_ ((sleeve_eventually hy).mono fun _ hz => e hz)).trans (v _ hy)
  exact (HolAt.const _).smul (pull_holAt hol chart)

/-! ## Price comparisons -/

variable {δ : ℝ}

theorem price_in (hy : y ∈ sleeve w) (r : Price δ (g (b.via m y))) :
    Price (δ - 20*w) (b.importMetric m g y) := by
  have j := k.via_rate.price_jac hy
  change Price _ (cargo _ _ _ _)
  rw [cargo_apply, twist, ← inv_pow]
  zprice [j, r, k.valid.spine.len.inv, k.wide, k.nonneg]

theorem price_out (hy : y ∈ sleeve w) (r : Price δ (b.importMetric m g y)) :
    Price (δ - 20*w) (g (b.via m y)) := by
  rw [k.unload_eq (g := g) hy, unload, twist]
  zprice [(k.via_info hy).2, r, k.valid.spine.len.val, k.wide, k.nonneg]

theorem sub_price_in (hy : y ∈ sleeve w) (r : Price δ (g (b.via m y) - h (b.via m y))) :
    Price (δ - 20*w) (b.importMetric m g y - b.importMetric m h y) := by
  have t := k.price_in (g := g - h) hy r
  change Price _ (cargo _ _ _ _) at t
  rw [cargo_sub] at t
  exact t

theorem sub_price_out (hy : y ∈ sleeve w) (r : Price δ (b.importMetric m g y - b.importMetric m h y)) :
    Price (δ - 20*w) (g (b.via m y) - h (b.via m y)) := by
  apply k.price_out (g := g - h) hy
  change Price _ (cargo _ _ _ _)
  rw [cargo_sub]
  exact r

theorem close_out (r : Close (sleeve w) δ (b.importMetric m g) (b.importMetric m h)) :
    Close (b.Z w) (δ - 20*w) g h := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := k.onto hx
  exact k.sub_price_out hy (r _ hy)

/-! ## Descent -/

private theorem fiber {z : K4} (r : Rig w h)
    (hy : y ∈ sleeve w) (hz : z ∈ sleeve w) (e : b.via m y = b.via m z) :
    unload b.spine.len (b.via m) h y = unload b.spine.len (b.via m) h z := by
  have d := (k.via_eq hy hz).mp e
  have d₂ := d.2.2.1
  have d₃ := d.2.2.2
  rw [moving, Spine.moving_two] at d₂
  rw [moving, Spine.moving_three] at d₃
  obtain ⟨a,u,i,hi,mv⟩ := as_shift4 d₂ d₃
  rw [mv] at d
  have ym : y = z + shift4 a u i := by rw [← mv]; abel
  rw [ym] at hy ⊢
  have j := jac_equiv (k.via_rate.atZ hz) (k.via_rate.atZ hy) (Affine.shift _)
    (Affine.shift 0) ((sleeve_eventually hz).mono fun z' hz' => by
      rw [add_zero, k.via_eq (sleeve_shift4 hz' ..) hz', add_sub_cancel_left]
      exact d)
  rw [mul_one, one_mul] at j
  rw [unload, unload, j, r.shift _ hz _ _ _ hi]

theorem descend (r : Rig w h) :
    ∃ g : Metric, EqOn (b.importMetric m g) h (sleeve w) := by
  classical
  choose f hf using show ∀ x ∈ b.Z w, ∃ y ∈ sleeve w, b.via m y = x from fun _ hx => k.onto hx
  refine ⟨fun x => if hx : x ∈ b.Z w then unload b.spine.len (b.via m) h (f x hx) else 0, ?_⟩
  intro y hy
  apply (cargo_iff k.len (k.via_info hy).1).mpr
  simp only [dite_eq_left (k.via_into hy)]
  obtain ⟨hz,e⟩ := hf _ (k.via_into hy)
  exact k.fiber r hz hy e

variable [TransferTheory] [FilterTheory]

theorem unload_adapted (hh : Adapted w (sleeve w) h) :
    Adapted (100*w) (sleeve w) (unload b.spine.len (b.via m) h) := by
  have hw := k.nonneg
  have lo : ∀ y ∈ sleeve w, Low (28*w) (Jac (b.via m) y).det := by
    intro y hy
    obtain ⟨d,p⟩ := k.via_info hy
    have j := p.detZ
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at j
    have r := j.inv (inv_ne_zero d)
    rw [inv_inv] at r
    exact r.mono (by norm_num; linarith)
  have j := (((k.via_rate.jac (sleeve_wide w)).matrix_inv lo
    (by positivity) (by positivity)).mono (v := 100*w) (by norm_num; linarith)).toAdapted
  exact (Adapted.const _).smul ((j.transpose.mul (hh.mono (by linarith))).mul j)

variable [D.Geo.Locate]

theorem descend_adapted (hh : Adapted w (sleeve w) h)
    (e : EqOn (b.importMetric m g) h (sleeve w)) :
    Adapted (107*w) (b.Z w) g := by
  let f := unload b.spine.len (b.via m) h
  have eq : ∀ y ∈ sleeve w, g (b.via m y) = f y :=
    fun _ hy => (cargo_iff k.len (k.via_info hy).1).mp (e hy)
  have a := k.unload_adapted hh
  have hw := k.nonneg
  constructor
  · obtain ⟨r,hr⟩ := k.reader
    obtain ⟨t,ht⟩ := a.lifts
    refine ⟨t ∘ r, ?_⟩
    intro x hx X rx
    obtain ⟨y,hy,rfl,ry⟩ := hr x hx X rx
    rw [eq y hy]; exact ht hy ry
  intro x hx
  obtain ⟨y,hy,rfl⟩ := k.onto hx
  have v := a.comp_shift (k.patch_rate hy)
    (fun _ hz => (k.via_back hy hz).1) (by positivity)
  have hv := (v.mono (v := 107*w) (by linarith)).hol _ mem_disc_self
  apply hv.congr
  intro z hz
  obtain ⟨m,r⟩ := k.via_back hy (disc_anti (by linarith) hz)
  exact ((congrArg g r.symm).trans (eq _ m)).symm

/-- Descend a rig correction, retaining its gain up to a width loss. -/
theorem deliver (r : Rig w h) (a : Adapted w (sleeve w) h)
    (p : ∀ y ∈ sleeve w, Price δ (h y)) (l : 0 ≤ δ) :
    ∃ g : Metric, EqOn (b.importMetric m g) h (sleeve w) ∧
      Rate (107*w) (b.Z w) g ∧
      ∀ x ∈ b.Z w, Price (δ - 20*w) (g x) := by
  obtain ⟨g,e⟩ := k.descend r
  have q : ∀ x ∈ b.Z w, Price (δ - 20*w) (g x) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := k.onto hx
    apply k.price_out hy
    rw [e hy]
    exact p y hy
  have hw := k.nonneg
  refine ⟨g, e, ⟨k.descend_adapted a e, ?_⟩, q⟩
  intro x hx z hz
  exact (q _ (k.collar.disc_cinch hx (disc_anti (by linarith [k.wide]) hz))).mono (by linarith)

end Anchor.Rack.Depot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

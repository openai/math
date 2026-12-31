module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane
public import OAI.Analysis.AsymptoticField.GrowthTac.Col.Av.MagnitudeTactic
public import OAI.Analysis.AsymptoticField.StandardScale.Elem
public import OAI.Analysis.AsymptoticField.StandardScale.Param
public import OAI.Analysis.AsymptoticField.StandardScale.Inverse

/-!
# Plane calculus at ordinary scales

* Growth rules `ptrop`; chord bound.
* `fun_prop` for ordinary regularity; jet rules with costs.
* Neighborhood bases with ordinary radii.
* Inverse function theorem: nondegenerate Jacobian on ordinary
  scales suffices for a good local inverse.
-/

open OAI.Analysis.AsymptoticField.SequenceGrowth OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.AsymptoticField OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer

open Analysis.AsymptoticField Filter Set
open scoped FastCol Topology

variable [Scale]

namespace Meridian
section comparisons

/-!
## Growth comparisons in the meridian plane

Extends `actrop` with rules for the radius and planar algebra.
-/

variable (x y : Plane) (s t : 𝓡)

lemma cmag_le_rad : cmag x ≤ rad x := by
  rw [cmag_prod, cmag_real, cmag_real]
  exact max_le (abs_fst_le_rad x) (abs_snd_le_rad x)

lemma rad_le_cmag : rad x ≤ 2 * cmag x := by
  rw [two_mul, cmag_prod, cmag_real, cmag_real]
  exact (rad_le x).trans (add_le_add (le_max_left ..) (le_max_right ..))

namespace PlaneTrop

open GrowthTac LossCone GrowthTac.Col

variable {c : LossCone} (hc : colSharp.Refines c)

local notation "ν[" x "]" => c.val (clean x)
local notation "μ[" x "]" => c.val (clean (cmag x))

include hc in
lemma radius :
    Ev i, Trop.Trigger (ν[rad x] i) (μ[x] i ≤ ν[rad x] i ∧ ν[rad x] i ≤ ν[2] i * μ[x] i) := by
  refine (nn_mono hc (cmag_nonneg _) (cmag_le_rad x)).and ?_
  have h := nn_mono hc (rad_nonneg _) (rad_le_cmag x)
  have e := mul_eq (x := 2) (y := cmag x) hc
  filter_upwards [h, e] with i h e
  exact h.trans_eq e

-- Trigger "radius" too when we first see a cmag of a polar construction,
-- to help the tactic regard those as unit, comparable, etc.
lemma mag_hint :
    Ev i, Trop.Trigger (μ[x] i) (ν[rad x] i = ν[rad x] i) := holds_of_all (fun _ => rfl)

lemma piEq : Ev i, Trop.Trigger (ν[cpi] i)
    (ν[cpi] i = ν[fixed Real.pi] i ∧ 0 < ν[cpi] i) :=
  (of_eq _ rfl).and (of_ne _ cpi_ne_zero)
lemma pi_nn : 0 ≤ cpi := cpi_pos.le

lemma squared : Ev i, ν[rsq x] i = ν[rad x ^ 2] i := of_eq _ (sq_rad x).symm
lemma mul : Ev i, ν[rad (cmul x y)] i = ν[rad x * rad y] i := of_eq _ (rad_cmul ..)
lemma turn : Ev i, ν[rad (circ t)] i = ν[1] i := of_eq _ (rad_circ _)
lemma rotEq : Ev i, ν[rad (rot t x)] i = ν[rad x] i := of_eq _ (rad_rot ..)
lemma mirrorEq : Ev i, ν[rad (mirror x)] i = ν[rad x] i := of_eq _ (rad_mirror _)
lemma perpEq : Ev i, ν[rad (perp x)] i = ν[rad x] i := of_eq _ (rad_perp _)

section
include hc

lemma dotLe : Ev i, ν[dot x y] i ≤ ν[rad x * rad y] i :=
  mono hc ((abs_dot_le ..).trans (le_abs_self _))

lemma wedgeLe : Ev i, ν[wedge x y] i ≤ ν[rad x * rad y] i :=
  mono hc ((abs_wedge_le ..).trans (le_abs_self _))

-- Around scalar pairs also seed bounds on coordinates directly (ν rather than μ).
lemma fst : Ev i, ν[x.1] i ≤ μ[x] i :=
  mono hc (le_trans (by rw [cmag_prod, cmag_real]; exact le_max_left ..) (le_abs_self _))

lemma snd : Ev i, ν[x.2] i ≤ μ[x] i :=
  mono hc (le_trans (by rw [cmag_prod, cmag_real, cmag_real]; exact le_max_right ..)
    (le_abs_self _))

end

meta section

open Lean

def polarRule : Name → List Name
  | ``cmul => [``mul]
  | ``circ => [``turn]
  | ``rot => [``rotEq]
  | ``perp => [``perpEq]
  | ``mirror => [``mirrorEq]
  | _ => []

def planeRules (op : Op) : List (List Name) :=
  match op.head with
  | ``rad => [[``radius], polarRule op.inner]
  | ``cmag => if (polarRule op.inner).isEmpty then [] else [[``mag_hint]]
  | ``cpi => [[``piEq]]
  | ``rsq => [[``squared]]
  | ``dot => [[``dotLe]]
  | ``wedge => [[``wedgeLe]]
  | ``Prod.fst => [[``fst]]
  | ``Prod.snd => [[``snd]]
  | _ => []

def kit : Kit := { Av.kit with
  rules := fun op => planeRules op ++ Av.kit.rules op
  inspectArg := fun n => n == ``rad || Av.kit.inspectArg n
  nnRules := fun
    | ``cpi => [``pi_nn]
    | ``rad => [``rad_nonneg]
    | ``rsq => [``rsq_nonneg]
    | n => Av.kit.nnRules n
}

/-- Like `actrop`; additional magnitude rules for the plane operations.
Scalar projection upper bound from pair magnitude, for planar pairs.
Use `ctrop` or `actrop` when sufficient. -/
elab &"ptrop" args:growthArgs : tactic =>
  kit.tactic `ptrop args

end

end PlaneTrop

lemma limited_iff_rad : Limited x ↔ rad x ≼ₐ 1 := by
  constructor <;> intro h <;> ptrop [h]

lemma limited_iff_rsq : Limited x ↔ rsq x ≼ₐ 1 := by
  constructor <;> intro h <;> ptrop [h]

lemma anear_iff_rad : x ≈ₛ y ↔ rad (x - y) ≺ₐ 1 := by
  constructor <;> intro h <;> ptrop [h]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.ANear.rad
    {x y} (h : x ≈ₛ y) : rad x ≈ₛ rad y := by
  ptrop [h, abs_rad_sub_rad_le x y]

/-! ### Chord length -/

lemma rsq_sub : rsq (x - y) = rsq x - 2 * dot x y + rsq y := by
  rw [sub_eq_add_neg, rsq_add, rsq_neg, dot_neg_right, mul_neg]
  rfl

lemma dot_circ : dot (circ s) (circ t) = ccos (2 * cpi * (s - t)) := by
  rw [mul_sub, ccos_sub]
  rfl

lemma rsq_chord : rsq (circ s - circ t) = 2 * (1 - ccos (2 * cpi * (s - t))) := by
  rw [rsq_sub, dot_circ, rsq_circ, rsq_circ]
  ring

lemma chord_lower {s t} (h : |s - t| ≤ 1 / 2) :
    4 * |s - t| ≤ rad (circ s - circ t) := by
  have hp : 0 < 2 * cpi := mul_pos zero_lt_two cpi_pos
  have hu : |2 * cpi * (s - t)| ≤ cpi := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by ring)
  have hb : ccos (2 * cpi * (s - t)) ≤ 1 - 8 * (s - t) ^ 2 :=
    (ccos_le_one_sub_mul_sq hu).trans_eq (by field_simp; ring)
  rw [← sq_le_sq₀ (by positivity) (rad_nonneg _), mul_pow, sq_abs, sq_rad, rsq_chord]
  linear_combination 2 * hb

end comparisons

/-! ## Elementary operations -/

lemma avAt_circ (t) : AvRegAt circ t := by
  have h := (AvMapAt.id (x := t)).smul_const (show Limited (2 * cpi) by ptrop)
  exact ((avAt_ccos _).comp_map h).prod ((avAt_csin _).comp_map h)

end Meridian

namespace Asymptotic
open HarmonicTransfer Meridian

lemma ANear.circ {s t} (h : s ≈ₛ t) : circ s ≈ₛ circ t := (avAt_circ t).anear h

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]
variable {x : X} {f g : X → Plane} {u v : X → 𝓡}

section
variable [FiniteDimensional ℝ X₀]

section

omit [FiniteDimensional ℝ X₀]

@[fun_prop] lemma AvRegAt.perp (hf : AvRegAt f x) :
    AvRegAt (fun t => perp (f t)) x := by unfold Meridian.perp; fun_prop

@[fun_prop] lemma AvRegAt.mirror (hf : AvRegAt f x) :
    AvRegAt (fun t => mirror (f t)) x := by unfold Meridian.mirror; fun_prop

@[fun_prop] lemma AvRegAt.dot (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun t => dot (f t) (g t)) x := by unfold Meridian.dot; fun_prop

@[fun_prop] lemma AvRegAt.wedge (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun t => wedge (f t) (g t)) x := by unfold Meridian.wedge; fun_prop

@[fun_prop] lemma AvRegAt.cmul (hf : AvRegAt f x) (hg : AvRegAt g x) :
    AvRegAt (fun t => cmul (f t) (g t)) x := by unfold Meridian.cmul; fun_prop

@[fun_prop] lemma AvRegAt.rsq (hf : AvRegAt f x) :
    AvRegAt (fun t => rsq (f t)) x := by unfold Meridian.rsq; fun_prop

lemma AvMapAt.circ (hu : AvMapAt u x) :
    AvRegAt (fun t => circ (u t)) x := (avAt_circ _).comp_map hu

@[fun_prop] lemma AvRegAt.circ (hu : AvRegAt u x) :
    AvRegAt (fun t => circ (u t)) x := AvMapAt.circ hu.map

@[fun_prop] lemma AvRegAt.rot (hu : AvRegAt u x) (hf : AvRegAt f x) :
    AvRegAt (fun t => rot (u t) (f t)) x := by unfold Meridian.rot; fun_prop

@[fun_prop] lemma AvRegAt.roundShort (hu : AvRegAt u x) (hv : AvRegAt v x) :
    AvRegAt (fun t => roundShort (u t) (v t)) x := by
  unfold Meridian.roundShort
  fun_prop (disch := ptrop)

@[fun_prop] lemma AvReg.perp (hf : AvReg f) :
    AvReg (fun t => perp (f t)) := fun _ h => AvRegAt.perp (hf h)

@[fun_prop] lemma AvReg.mirror (hf : AvReg f) :
    AvReg (fun t => mirror (f t)) := fun _ h => AvRegAt.mirror (hf h)

@[fun_prop] lemma AvReg.dot (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun t => dot (f t) (g t)) := fun _ h => AvRegAt.dot (hf h) (hg h)

@[fun_prop] lemma AvReg.wedge (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun t => wedge (f t) (g t)) := fun _ h => AvRegAt.wedge (hf h) (hg h)

@[fun_prop] lemma AvReg.cmul (hf : AvReg f) (hg : AvReg g) :
    AvReg (fun t => cmul (f t) (g t)) := fun _ h => AvRegAt.cmul (hf h) (hg h)

@[fun_prop] lemma AvReg.rsq (hf : AvReg f) :
    AvReg (fun t => rsq (f t)) := fun _ h => AvRegAt.rsq (hf h)

@[fun_prop] lemma AvReg.circ (hu : AvReg u) :
    AvReg (fun t => circ (u t)) := fun _ h => AvRegAt.circ (hu h)

@[fun_prop] lemma AvReg.rot (hu : AvReg u) (hf : AvReg f) :
    AvReg (fun t => rot (u t) (f t)) := fun _ h => AvRegAt.rot (hu h) (hf h)

@[fun_prop] lemma AvReg.roundShort (hu : AvReg u) (hv : AvReg v) :
    AvReg (fun t => roundShort (u t) (v t)) := fun _ h => AvRegAt.roundShort (hu h) (hv h)

@[fun_prop] lemma AvRegAt.rad (hf : AvRegAt f x)
    (h : 1 ≼ₐ rad (f x)) : AvRegAt (fun t => rad (f t)) x :=
  (rsq hf).csqrt (by ptrop [h]) (by ptrop [h])

@[fun_prop] lemma AvReg.rad (hf : AvReg f)
    (h : ∀ x, Limited x → 1 ≼ₐ rad (f x)) : AvReg (fun t => rad (f t)) :=
  fun _ hx => AvRegAt.rad (hf hx) (h _ hx)

end

end

/-! ### Jet algebra -/

variable {w : VScale} {P : Set X} {A B : 𝓡}

section

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀]

lemma VJet.rad_eval (hf : VJet w P f x A) : w.le (rad (f x)) A :=
  (w.of_arch (show rad (f x) ≼ₐ cmag (f x) by ptrop)).trans hf.eval

lemma VJet.perp (hf : VJet w P f x A) :
    VJet w P (fun t => perp (f t)) x A := hf.snd.neg.prod hf.fst

lemma VJet.mirror (hf : VJet w P f x A) :
    VJet w P (fun t => mirror (f t)) x A := hf.fst.prod hf.snd.neg

lemma VJet.dot (hf : VJet w P f x A) (hg : VJet w P g x B) :
    VJet w P (fun t => dot (f t) (g t)) x (A * B) :=
  (hf.fst.mul hg.fst).add (hf.snd.mul hg.snd)

lemma VJet.wedge (hf : VJet w P f x A) (hg : VJet w P g x B) :
    VJet w P (fun t => wedge (f t) (g t)) x (A * B) :=
  (hf.fst.mul hg.snd).sub (hf.snd.mul hg.fst)

lemma VJet.cmul (hf : VJet w P f x A) (hg : VJet w P g x B) :
    VJet w P (fun t => cmul (f t) (g t)) x (A * B) :=
  ((hf.fst.mul hg.fst).sub (hf.snd.mul hg.snd)).prod
    ((hf.fst.mul hg.snd).add (hf.snd.mul hg.fst))

lemma VJet.rsq (hf : VJet w P f x A) :
    VJet w P (fun t => rsq (f t)) x (A ^ 2) := (hf.fst.pow _).add (hf.snd.pow _)

end

omit [ModelNorm X fun _ => X₀] in
lemma VJet.rad [FiniteDimensional ℝ X₀] (hf : VJet w P f x A)
    (hne : f x ≠ 0) (h : w.le A (rad (f x))) :
    VJet w P (fun t => rad (f t)) x A :=
  ((rsq hf).csqrt (rsq_pos.mpr hne)
    (by rw [← sq_rad, sq, sq]; exact h.mul h)).mono (rad_eval hf)

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
lemma VJetOffset.circ (hu : VJetOffset w P u x 1) :
    VJet w P (fun t => circ (u t)) x 1 :=
  ((avAt_circ _).jetNorm_ball w).comp hu.map

omit [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
lemma VJet.rot (hf : VJet w P f x A) (hu : VJetOffset w P u x 1) :
    VJet w P (fun t => rot (u t) (f t)) x A :=
  (cmul (VJetOffset.circ hu) hf).mono (by rw [one_mul]; exact w.refl _)

end Asymptotic

namespace Meridian
namespace Long

/-! ## Neighborhood bases -/

/-- Positive on ordinary scales (not necessarily limited). -/
@[expose] def Above (a : 𝓡) := 0 < a ∧ 1 ≼ₐ a

variable {a b : 𝓡}

lemma Above.pos (h : Above a) : 0 < a := h.1

lemma Above.fat (h : Above a) : 1 ≼ₐ a := h.2

lemma Above.eventually (h : Above a) : ∀ᶠ b in aNhd a, Above b :=
  (pos_unit_eventually h.pos h.fat).and (unit_eventually h.fat)

lemma Above.min (ha : Above a) (hb : Above b) : Above (min a b) := by
  cases min_choice a b with
  | inl e => simpa [e]
  | inr e => simpa [e]

lemma Above.mul (h : Above a) (k : Above b) : Above (a * b) :=
  ⟨mul_pos h.pos k.pos, by ctrop [h.fat, k.fat]⟩

lemma Above.mono (h : Above a) (e : a ≤ b) : Above b :=
  ⟨h.pos.trans_le e, by ctrop [h.pos, h.fat, e]⟩

lemma above_fixed {r : ℝ} (h : 0 < r) : Above (fixed r) :=
  ⟨by simpa using (fixed_lt.mpr h), by ctrop [h]⟩

lemma Above.div_two (h : Above a) : Above (a / 2) :=
  ⟨half_pos h.pos, by ctrop [h.fat]⟩

lemma Above.sq (h : Above a) : Above (a ^ 2) :=
  ⟨pow_pos h.pos _, by ctrop [h.fat]⟩

lemma Above.fixed_le (h : Above a) : ∃ r : ℝ, 0 < r ∧ fixed r ≤ a := by
  have hn : ¬ (a ≈ₛ 0) := by intro he; ptrop [h.fat, he]
  rw [anear_iff] at hn
  simpa [cmag_real, abs_of_pos h.pos] using hn

section
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]

omit [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
lemma mag_basis (x : X) : (aNhd x).HasBasis Above (fun r => {y | cmag (y - x) < r}) :=
  (aNhd_basis x).to_hasBasis
    (fun _ hr => ⟨_, above_fixed hr, Subset.rfl⟩)
    (by
      intro r hr
      obtain ⟨s, hs, hs'⟩ := hr.fixed_le
      exact ⟨_, hs, fun _ h => lt_of_lt_of_le h hs'⟩)

omit [NormedSpace 𝓡 X] [NormedSpace ℝ X₀] [ModelNorm X fun _ => X₀] in
lemma mag_basis_zero :
    (aNhd (0 : X)).HasBasis Above (fun r => {y | cmag y < r}) := by
  simpa only [sub_zero] using mag_basis (0 : X)

variable [FiniteDimensional ℝ X₀]

lemma separate {x y : X} (h : ¬ x ≈ₛ y) :
    ∀ᶠ p in aNhd x ×ˢ aNhd y, p.1 ≠ p.2 := by
  rw [anear_iff] at h
  push Not at h
  obtain ⟨r, hr, hxy⟩ := h
  rw [← aNhd_prod (x, y)]
  have i := AvMapAt.id (x := (x, y))
  filter_upwards [(i.fst.sub i.snd).tendsto ((aNhd_basis (x - y)).mem_of_mem hr)]
    with z hz e
  apply hxy.not_gt
  simpa only [e, sub_self, zero_sub, cmag_neg] using (show cmag ((z.1 - z.2) - (x - y)) < _ from hz)

omit [FiniteDimensional ℝ X₀] in
lemma Above.along {x : X} {f : X → 𝓡} (h : Above (f x)) (hf : AvMapAt f x) :
    ∀ᶠ y in aNhd x, Above (f y) :=
  hf.tendsto.eventually h.eventually

end

lemma rad_basis (x : Plane) :
    (aNhd x).HasBasis Above (fun r => {y | rad (y - x) < r}) :=
  (mag_basis x).to_hasBasis
    (fun _ h => ⟨_, h, fun _ he => lt_of_le_of_lt (cmag_le_rad _) he⟩)
    (fun _ h => ⟨_, h.div_two, fun y he =>
      (rad_le_cmag (y - x)).trans_lt ((lt_div_iff₀' zero_lt_two).mp he)⟩)

lemma rad_basis_zero : (aNhd (0 : Plane)).HasBasis Above (fun r => {y | rad y < r}) := by
  simpa only [sub_zero] using rad_basis 0

end Long

/-! ## Solving and descent -/

section
variable {F : Plane → Plane} {q : Plane}

lemma jac_solve_limited (hf : AvMapAt F q) (h : 1 ≼ₐ jac F q) {w : Plane} (hw : Limited w) :
    ∃ z, Limited z ∧ fderiv 𝓡 F q z = w := by
  obtain ⟨z, rfl⟩ := (bijective_of_jac (ne_zero_arch_unit h)).2 w
  have h₁ := hf.fderiv (limited_one.prod limited_zero)
  have h₂ := hf.fderiv (limited_zero.prod limited_one)
  exact ⟨z, by ptrop [h, hw, h₁, h₂, jac_split F q z], rfl⟩

end

namespace Long

variable {f : Plane → Plane} {x : Plane}

/-- Positively oriented chart about a point, on ordinary scales. -/
structure Panel (f : Plane → Plane) (x : Plane) : Prop where
  av : AvRegAt f x
  above : Above (jac f x)

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.AvMapAt.plane_inverse
    (h : AvMapAt f x)
    (ha : 1 ≼ₐ jac f x) :
    ∃ g : Plane → Plane, AvMapAt g (f x) ∧
      (∀ᶠ y in aNhd x, g (f y) = y) ∧ (∀ᶠ z in aNhd (f x), f (g z) = z) :=
  av_inverse h (fun _ => jac_solve_limited h ha)

lemma Panel.inverse (h : Panel f x) :
    ∃ g : Plane → Plane, AvMapAt g (f x) ∧
      (∀ᶠ y in aNhd x, g (f y) = y) ∧ (∀ᶠ z in aNhd (f x), f (g z) = z) :=
  Asymptotic.AvMapAt.plane_inverse h.av.map h.above.fat

lemma Panel.inj (h : Panel f x) : ∃ S ∈ aNhd x, InjOn f S := by
  obtain ⟨g, -, hl, -⟩ := h.inverse
  exact ⟨_, hl, Set.LeftInvOn.injOn (f₁' := g) (fun _ hy => hy)⟩

lemma jac_av (h : AvMapAt f x) : AvRegAt (jac f) x := by
  unfold jac
  simp only [← dirDerivWithin_univ]
  exact Asymptotic.AvRegAt.wedge (h.cd (limited_one.prod limited_zero))
    (h.cd (limited_zero.prod limited_one))

lemma Panel.eventually (h : Panel f x) : ∀ᶠ y in aNhd x, Panel f y := by
  filter_upwards [h.av.eventually, h.above.along (jac_av h.av.map).map]
    with _ ha hj using ⟨ha, hj⟩

lemma Panel.descend_eventually (h : Panel f x) {P : Plane → Prop}
    (hP : ∀ᶠ y in aNhd x, P (f y)) : ∀ᶠ y in aNhd (f x), P y := by
  obtain ⟨g, hg, hl, hr⟩ := h.inverse
  have ht := hg.tendsto
  rw [of_aNhd hl] at ht
  filter_upwards [ht.eventually hP, hr] with y hp e
  rwa [e] at hp

variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)] [FiniteDimensional ℝ Y₀]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.AvMapAt.descend_plane
    (h : AvMapAt f x) (ha : 1 ≼ₐ jac f x) {F : Plane → Y}
    (hF : AvRegAt (fun y => F (f y)) x) : AvRegAt F (f x) := by
  obtain ⟨g, hg, hl, hr⟩ := Asymptotic.AvMapAt.plane_inverse h ha
  have hF' : AvRegAt (fun y => F (f y)) (g (f x)) := by rwa [of_aNhd hl]
  exact (hg.thenAv hF').congr (hr.mono fun _ e => congrArg F e.symm)

lemma Panel.descend
    (h : Panel f x) {F : Plane → Y}
    (hF : AvRegAt (fun y => F (f y)) x) : AvRegAt F (f x) :=
  Asymptotic.AvMapAt.descend_plane h.av.map h.above.fat hF

omit [FiniteDimensional ℝ Y₀] in
lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.AvMapAt.jac_right
    {f : Y × Plane → Plane} {x : Y × Plane}
    (hf : AvMapAt f x) : AvRegAt (fun y => jac (fun z => f (y.1, z)) y.2) x := by
  have h {d : Plane} (hd : Limited d) :
      AvRegAt (fun y => dirDerivWithin univ d (fun z => f (y.1, z)) y.2) x := by
    refine (hf.cd (limited_zero.prod hd)).congr ?_
    exact hf.eventually.mono fun y hy => hy.reg.dirDerivWithin_right d
  simp only [jac, ← dirDerivWithin_univ]
  exact Asymptotic.AvRegAt.wedge (h (limited_one.prod limited_zero))
    (h (limited_zero.prod limited_one))

end Long
end Meridian
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

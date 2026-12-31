module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Tactic.DeriveFintype

/-!
# Flattened jets for statistical synthesis (V.D)

Jets through second derivatives with a single array index `JetIx`. Hessians use ordered
partials, outer index first. `jham` uses a fixed linear extension of differentiation even
on nonsmooth inputs: convenient algebraically when building literal polynomial operations.
It is local at every point, behaves well under rescaling and is natural in the target.

`jPhys` applies to physical punctured coordinates, normalizes by the radius and enforces
an exact zero at the puncture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

noncomputable section

open EAlg WJ Filter
open scoped Topology ContDiff FastInstances

/-! ## Total differentiation -/

variable {X E F : Type*}

private theorem existsDeriv :
    ∃ d : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ f g, HasDerivAt f g 0 → d f = g := by
  let s : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | DifferentiableAt ℝ f 0}
      zero_mem' := differentiableAt_const _
      add_mem' := fun h g => DifferentiableAt.add h g
      smul_mem' := fun c _ h => DifferentiableAt.const_smul h c }
  let d : s →ₗ[ℝ] ℝ :=
    { toFun := fun f => deriv (f : ℝ → ℝ) 0
      map_add' := fun f g => deriv_add f.2 g.2
      map_smul' := fun c f => deriv_const_smul c f.2 }
  obtain ⟨d', hd⟩ := d.exists_extend
  exact ⟨d', fun f _ h => (DFunLike.congr_fun hd ⟨f, h.differentiableAt⟩).trans h.deriv⟩

section

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A linear extension of directional differentiation. -/
public def hdiff (v : X) (f : X → E) (x : X) : E :=
  (Module.evalEquiv ℝ E).symm
    { toFun := fun l => existsDeriv.choose (fun t => l (f (x + t • v)))
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun r l => map_smul existsDeriv.choose r (fun t => l (f (x + t • v))) }

private theorem dual_hdiff (v : X) (f : X → E) (x : X) (l : E →ₗ[ℝ] ℝ) :
    l (hdiff v f x) = existsDeriv.choose (fun t => l (f (x + t • v))) := by
  change Module.evalEquiv ℝ E (hdiff v f x) l = _
  unfold hdiff
  rw [LinearEquiv.apply_symm_apply]
  rfl

attribute [local irreducible] hdiff

private theorem eq_of_dual {a b : E} (h : ∀ l : E →ₗ[ℝ] ℝ, l a = l b) : a = b :=
  (Module.evalEquiv ℝ E).injective (LinearMap.ext h)

public section

theorem hdiff_map (v : X) (f : X → E) (x : X) (L : E →ₗ[ℝ] F) :
    hdiff v (fun y => L (f y)) x = L (hdiff v f x) :=
  eq_of_dual fun l => (dual_hdiff ..).trans (dual_hdiff v f x (l.comp L)).symm

theorem hdiff_add (v : X) (f g : X → E) (x : X) :
    hdiff v (f + g) x = hdiff v f x + hdiff v g x := by
  refine eq_of_dual fun l => ?_
  simp only [dual_hdiff, Pi.add_apply, map_add]
  exact map_add _ _ _

theorem hdiff_smul (v : X) (f : X → E) (r : ℝ) (x : X) :
    hdiff v (r • f) x = r • hdiff v f x :=
  hdiff_map v f x (r • LinearMap.id)

theorem hdiff_sub (v : X) (f g : X → E) (x : X) :
    hdiff v (f - g) x = hdiff v f x - hdiff v g x := by
  rw [sub_eq_add_neg f, ← neg_one_smul ℝ g, hdiff_add, hdiff_smul, neg_one_smul, sub_eq_add_neg]

theorem hdiff_affine (v : X) (f : X → E) (x a : X) (r : ℝ) :
    hdiff v (fun y => f (a + r • y)) x = hdiff (r • v) f (a + r • x) := by
  refine eq_of_dual fun l => ?_
  simp only [dual_hdiff, smul_add, ← add_assoc]
  refine congrArg _ (funext fun t => ?_)
  rw [smul_comm r t]

theorem hdiff_eq {f : X → E} {x : X} (v : X) (hf : DifferentiableAt ℝ f x) :
    hdiff v f x = fderiv ℝ f x v := by
  refine eq_of_dual fun l => (dual_hdiff ..).trans (existsDeriv.choose_spec _ _ ?_)
  have e : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have e' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (e'.comp_hasDerivAt _ e)

theorem hdiff_congr (v : X) {f g : X → E} {x : X} (h : f =ᶠ[𝓝 x] g) :
    hdiff v f x = hdiff v g x := by
  have H : HasFDerivAt (f - g) (0 : X →L[ℝ] E) x :=
    (hasFDerivAt_const (0:E) x).congr_of_eventuallyEq (h.mono fun _ h => sub_eq_zero.mpr h)
  rw [← sub_eq_zero, ← hdiff_sub, hdiff_eq v H.differentiableAt, H.fderiv]
  rfl

end
end

@[expose] public section

section
open SmoothBranching.Extensions
variable {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Scaled partials with linear extension. -/
def hpds (r : ℝ) : List (Fin n) → (V n → E) → V n → E
  | [], f => f
  | i :: l, f => hdiff (r • Pi.single i 1) (hpds r l f)

variable (r : ℝ) (l : List (Fin n))

theorem hpds_add (f g : V n → E) (x : V n) :
    hpds r l (f + g) x = hpds r l f x + hpds r l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : hpds r l (f + g) = hpds r l f + hpds r l g := funext ih
    rw [hpds, h, hdiff_add]
    rfl

theorem hpds_map (f : V n → E) (x : V n) (L : E →ₗ[ℝ] F) :
    hpds r l (fun y => L (f y)) x = L (hpds r l f x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [hpds, funext ih, hdiff_map]
    rfl

theorem hpds_congr {f g : V n → E} {x : V n} (h : f =ᶠ[𝓝 x] g) :
    hpds r l f x = hpds r l g x := by
  induction l generalizing x with
  | nil => exact h.eq_of_nhds
  | cons i l ih =>
    exact hdiff_congr _ (h.eventuallyEq_nhds.mono fun _ h => ih h)

theorem hpds_affine (f : V n → E) (a : V n) (s : ℝ) (x : V n) :
    hpds r l (fun y => f (a + s • y)) x = hpds (s * r) l f (a + s • x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [hpds, funext ih, hdiff_affine, ← mul_smul]
    rfl

theorem hpds_eq {f : V n → E} {x : V n} (hf : ContDiffAt ℝ l.length f x) :
    hpds r l f x = r ^ l.length • pds l f x := by
  induction l generalizing x with
  | nil =>
    rw [List.length_nil, pow_zero, one_smul]
    rfl
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_succ] at hf
    have h : hpds r l f =ᶠ[𝓝 x] r ^ l.length • pds l f :=
      (hf.of_le le_self_add |>.eventually (by simp)).mono fun _ h => ih h
    have hd := hf.pds l (m := 1) (add_comm ..).le |>.differentiableAt one_ne_zero
    rw [hpds, hdiff_congr _ h, hdiff_smul, hdiff_eq _ hd, map_smul, ← mul_smul, List.length_cons,
      pow_succ]
    rfl

end

/-! ## Slots -/

inductive DiffSlot where
  | val
  | grad (i : Ix)
  | hess (i j : Ix)
  deriving DecidableEq, Fintype, Inhabited

variable {K K' : Type}

namespace DiffSlot

def list : DiffSlot → List Ix
  | val => []
  | grad i => [i]
  | hess i j => [i, j]

def order (d : DiffSlot) : ℕ := d.list.length

theorem order_le (d : DiffSlot) : d.order ≤ 2 := by
  cases d
  · exact Nat.zero_le _
  · exact Nat.le_succ 1
  · exact Nat.le_refl _

section

variable [CommSemiring K]

def monom : DiffSlot → Vec K → K
  | val, _ => 1
  | grad i, ξ => ξ i
  | hess i j, ξ => ξ i * ξ j

theorem monom_smul (d : DiffSlot) (r : K) (ξ : Vec K) :
    d.monom (r • ξ) = r ^ d.order * d.monom ξ := by
  cases d
  · change 1 = r ^ 0 * 1
    rw [pow_zero, one_mul]
  · exact (congrArg (· * _) (pow_one r)).symm
  · exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (sq r).symm)

end

theorem sum_split {M : Type*} [AddCommMonoid M] (f : DiffSlot → M) :
    ∑ d, f d = f .val + (∑ i, f (.grad i)) + ∑ i, ∑ j, f (.hess i j) := by
  let e : (Unit ⊕ Ix) ⊕ (Ix × Ix) ≃ DiffSlot :=
    { toFun
        | .inl (.inl _) => .val
        | .inl (.inr i) => .grad i
        | .inr (i, j) => .hess i j
      invFun
        | .val => .inl (.inl ())
        | .grad i => .inl (.inr i)
        | .hess i j => .inr (i, j)
      left_inv := by rintro ((a | i) | d) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  rw [← e.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type]
  rfl

end DiffSlot

/-- Includes tensor index. -/
abbrev JetIx := DiffSlot × SymIx

abbrev Jets (K : Type) := JetIx → K

namespace Jets

def part (j : Jets K) (d : DiffSlot) : Ten K := fun i => j (d, i)

def of (f : DiffSlot → Ten K) : Jets K := fun i => f i.1 i.2

theorem ext {j k : Jets K} (h : ∀ d, j.part d = k.part d) : j = k :=
  funext fun _ => congrFun (h _) _

def toWJ (j : Jets K) : Jet2 (Ten K) :=
  ((j.part .val, fun i => j.part (.grad i)), fun i k => j.part (.hess i k))

def ofWJ (j : Jet2 (Ten K)) : Jets K :=
  of fun
    | .val => j.1.1
    | .grad i => j.1.2 i
    | .hess i k => j.2 i k

theorem toWJ_ofWJ (j : Jet2 (Ten K)) : toWJ (ofWJ j) = j := rfl

theorem ofWJ_toWJ (j : Jets K) : ofWJ j.toWJ = j :=
  ext fun d => by cases d <;> rfl

def const [Zero K] (u : Ten K) : Jets K :=
  of fun
    | .val => u
    | _ => 0

variable {R : Type*}

theorem part_add [Add K] (j k : Jets K) (d : DiffSlot) :
    (j + k).part d = j.part d + k.part d := rfl

theorem part_smul [SMul R K] (r : R) (j : Jets K) (d : DiffSlot) :
    (r • j).part d = r • j.part d := rfl

theorem toWJ_add [Add K] (j k : Jets K) : (j + k).toWJ = j.toWJ + k.toWJ := rfl

theorem toWJ_smul [SMul R K] (r : R) (j : Jets K) : (r • j).toWJ = r • j.toWJ := rfl

/-- Scale derivative slots. -/
def scale [Monoid R] [SMul R K] (r : R) (j : Jets K) : Jets K :=
  fun i => (r ^ i.1.order) • j i

theorem part_scale [Monoid R] [SMul R K] (r : R) (j : Jets K) (d : DiffSlot) :
    (j.scale r).part d = (r ^ d.order) • j.part d := rfl

theorem scale_add [Monoid R] [AddCommMonoid K] [DistribMulAction R K] (r : R) (j k : Jets K) :
    (j + k).scale r = j.scale r + k.scale r :=
  funext fun _ => smul_add ..

theorem scale_smul {S : Type*} [Monoid R] [SMul R K] [SMul S K] [SMulCommClass R S K]
    (r : R) (s : S) (j : Jets K) :
    (s • j).scale r = s • j.scale r :=
  funext fun _ => smul_comm ..

theorem scale_one [Monoid R] [MulAction R K] (j : Jets K) : j.scale (1 : R) = j :=
  funext fun _ => by rw [scale, one_pow, one_smul]

theorem scale_mul [CommMonoid R] [MulAction R K] (r s : R) (j : Jets K) :
    j.scale (r * s) = (j.scale s).scale r :=
  funext fun _ => by simp only [scale, mul_pow, mul_smul]

theorem scale_zero [Semiring R] [AddCommMonoid K] [Module R K] (j : Jets K) :
    j.scale (0 : R) = const (j.part .val) := by
  refine ext fun d => ?_
  rw [part_scale]
  cases d
  · change (0 : R) ^ 0 • _ = _
    rw [pow_zero, one_smul]
    rfl
  · change (0 : R) ^ 1 • _ = _
    rw [pow_one, zero_smul]
    rfl
  · change (0 : R) ^ 2 • _ = _
    rw [sq, zero_mul, zero_smul]
    rfl

section
variable [CommSemiring K]

/-- Jet of an exponential (include `i` in ξ when desired). -/
def plane (ξ : Vec K) (u : Ten K) : Jets K :=
  of fun d => d.monom ξ • u

theorem part_plane (ξ : Vec K) (u : Ten K) (d : DiffSlot) :
    (plane ξ u).part d = d.monom ξ • u := rfl

theorem plane_add (ξ : Vec K) (u v : Ten K) :
    plane ξ (u + v) = plane ξ u + plane ξ v :=
  ext fun d => smul_add (d.monom ξ) u v

theorem plane_smul [SMul R K] [SMulCommClass K R K]
    (r : R) (ξ : Vec K) (u : Ten K) : plane ξ (r • u) = r • plane ξ u :=
  ext fun d => smul_comm (d.monom ξ) r u

theorem scale_plane (r : K) (ξ : Vec K) (u : Ten K) :
    (plane ξ u).scale r = plane (r • ξ) u := by
  refine ext fun d => ?_
  rw [part_scale, part_plane, part_plane, d.monom_smul, mul_smul]

end

section
variable [RCLike K]

def wjEquiv : Jets K ≃L[ℝ] Jet2 (Ten K) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := toWJ
      invFun := ofWJ
      left_inv := ofWJ_toWJ
      right_inv := toWJ_ofWJ
      map_add' := toWJ_add
      map_smul' := toWJ_smul }

theorem scale_contDiff {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × Jets K => z.2.scale z.1) := by
  exact contDiff_pi.mpr fun i =>
    (contDiff_fst.pow _).smul (contDiff_pi.mp contDiff_snd i)

theorem plane_contDiff {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : Vec K × Ten K => plane z.1 z.2) := by
  refine contDiff_pi.mpr fun (d, i) => ?_
  change ContDiff ℝ n (fun z : Vec K × Ten K => d.monom z.1 * z.2 i)
  refine ContDiff.mul ?_ (contDiff_pi.mp contDiff_snd i)
  cases d with
  | val => exact contDiff_const
  | grad i => exact contDiff_pi.mp contDiff_fst i
  | hess i j => exact (contDiff_pi.mp contDiff_fst i).mul (contDiff_pi.mp contDiff_fst j)

end
end Jets

variable [RCLike K] [RCLike K']

section
variable (K) {ι : Type*}

/-- Real inclusion for arrays. -/
def injectVec : (ι → ℝ) →ₗ[ℝ] (ι → K) := RCLike.ofRealCLM.toLinearMap.compLeft _

theorem injectVec_apply (x : ι → ℝ) (i : ι) : injectVec K x i = (x i : K) := rfl

theorem injectVec_real (x : ι → ℝ) : injectVec ℝ x = x := rfl

theorem star_injectVec (x : ι → ℝ) : star (injectVec K x) = injectVec K x :=
  funext fun _ => RCLike.conj_ofReal _

theorem injectVec_part (j : Jets ℝ) (d : DiffSlot) :
    injectVec K (j.part d) = Jets.part (injectVec K j) d := rfl

theorem injectVec_scale (r : ℝ) (j : Jets ℝ) :
    injectVec K (j.scale r) = Jets.scale r (injectVec K j) :=
  Jets.ext fun d => map_smul (injectVec K) (r ^ d.order) (j.part d)

theorem Jets.scale_ofReal {K : Type} [RCLike K] (r : ℝ) (j : Jets K) :
    j.scale (r : K) = j.scale r := by
  funext i
  rw [scale, scale, ← RCLike.ofReal_pow]
  exact (IsScalarTower.algebraMap_smul K _ _)

theorem injectVec_plane (ξ : V 4) (u : Ten ℝ) :
    injectVec K (Jets.plane ξ u) = Jets.plane (injectVec K ξ) (injectVec K u) := by
  funext ⟨d, i⟩
  change ((d.monom ξ * u i : ℝ) : K) = d.monom (injectVec K ξ) * (u i : K)
  rw [RCLike.ofReal_mul]
  refine congrArg (· * (u i : K)) ?_
  cases d
  · exact RCLike.ofReal_one
  · rfl
  · exact RCLike.ofReal_mul _ _

end

/-! ## Jets on functions -/

/-- Flattened scaled jet. -/
def jham (r : ℝ) (f : V 4 → Ten K) (x : V 4) : Jets K :=
  Jets.of fun d => hpds r d.list f x

theorem jham_part (r : ℝ) (f : V 4 → Ten K) (x : V 4) (d : DiffSlot) :
    (jham r f x).part d = hpds r d.list f x := rfl

theorem jham_val (r : ℝ) (f : V 4 → Ten K) (x : V 4) :
    (jham r f x).part .val = f x := rfl

attribute [irreducible] jham

theorem jham_add (r : ℝ) (f g : V 4 → Ten K) (x : V 4) :
    jham r (f + g) x = jham r f x + jham r g x := by
  refine Jets.ext fun d => ?_
  rw [Jets.part_add, jham_part, jham_part, jham_part, hpds_add]

theorem jham_map (L : Ten K →ₗ[ℝ] Ten K') (r : ℝ) (f : V 4 → Ten K) (x : V 4) (d : DiffSlot) :
    (jham r (fun y => L (f y)) x).part d = L ((jham r f x).part d) := by
  rw [jham_part, jham_part, hpds_map]

theorem jham_smul {S : Type*} [DistribSMul S K] [SMulCommClass S ℝ K]
    (r : ℝ) (s : S) (f : V 4 → Ten K) (x : V 4) :
    jham r (s • f) x = s • jham r f x := by
  let L : Ten K →ₗ[ℝ] Ten K :=
    { toFun := fun x => s • x
      map_add' := smul_add s
      map_smul' := fun a x => smul_comm s a x }
  exact Jets.ext fun d => jham_map L r f x d

theorem jham_zero (r : ℝ) (x : V 4) : jham r (0 : V 4 → Ten K) x = 0 := by
  simpa only [zero_smul] using jham_smul r (0 : K) (0 : V 4 → Ten K) x

theorem jham_injectVec (K : Type) [RCLike K] (r : ℝ) (f : V 4 → Ten ℝ) (x : V 4) :
    jham r (fun y => injectVec K (f y)) x = injectVec K (jham r f x) :=
  Jets.ext fun d => jham_map (injectVec K) r f x d

theorem jham_star (r : ℝ) (f : V 4 → Ten K) (x : V 4) :
    jham r (star f) x = star (jham r f x) := by
  let L : Ten K →ₗ[ℝ] Ten K :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun _ _ => star_smul _ _ }
  exact Jets.ext fun d => jham_map L r f x d

theorem jham_affine (r : ℝ) (f : V 4 → Ten K) (a : V 4) (s : ℝ) (x : V 4) :
    jham r (fun y => f (a + s • y)) x = jham (s * r) f (a + s • x) := by
  refine Jets.ext fun d => ?_
  rw [jham_part, jham_part, hpds_affine]

theorem jham_translate (r : ℝ) (f : V 4 → Ten K) (x a : V 4) :
    jham r (fun y => f (y + a)) x = jham r f (x + a) := by
  simpa only [one_smul, one_mul, add_comm a] using jham_affine r f a 1 x

theorem jham_congr (r : ℝ) {f g : V 4 → Ten K} {x : V 4} (h : f =ᶠ[𝓝 x] g) :
    jham r f x = jham r g x := by
  refine Jets.ext fun d => ?_
  rw [jham_part, jham_part, hpds_congr _ _ h]

theorem jham_eq (r : ℝ) {f : V 4 → Ten K} {x : V 4} (hf : ContDiffAt ℝ 2 f x)
    (d : DiffSlot) :
    (jham r f x).part d = r ^ d.order • pds d.list f x := by
  rw [jham_part]
  exact hpds_eq _ _ (hf.of_le (by exact_mod_cast d.order_le))

theorem jham_ofWJ (r : ℝ) {f : V 4 → Ten K} {x : V 4} (hf : ContDiffAt ℝ 2 f x) :
    jham r f x = Jets.scale r (Jets.ofWJ (j2 f x)) := by
  refine Jets.ext fun d => ?_
  rw [jham_eq _ hf, Jets.part_scale]
  cases d <;> rfl

open Classical in
/-- Normalized jet on the physical punctured space, zero at the puncture. -/
def jPhys (f : V 4 → Ten K) (x : V 4) : Jets K :=
  if x = 0 then 0 else jham (rad x) f x

theorem jPhys_pos (f : V 4 → Ten K) {x : V 4} (h : x ≠ 0) :
    jPhys f x = jham (rad x) f x := ite_eq_right h

theorem jPhys_origin (f : V 4 → Ten K) : jPhys f 0 = 0 := ite_eq_left rfl

attribute [irreducible] jPhys

theorem jPhys_add (f g : V 4 → Ten K) (x : V 4) :
    jPhys (f + g) x = jPhys f x + jPhys g x := by
  by_cases h : x = 0
  · rw [h, jPhys_origin, jPhys_origin, jPhys_origin, add_zero]
  rw [jPhys_pos _ h, jPhys_pos _ h, jPhys_pos _ h, jham_add]

theorem jPhys_smul {S : Type*} [DistribSMul S K] [SMulCommClass S ℝ K]
    (s : S) (f : V 4 → Ten K) (x : V 4) :
    jPhys (s • f) x = s • jPhys f x := by
  by_cases h : x = 0
  · rw [h, jPhys_origin, jPhys_origin, smul_zero]
  rw [jPhys_pos _ h, jPhys_pos _ h, jham_smul]

theorem jPhys_zero (x : V 4) : jPhys (0 : V 4 → Ten K) x = 0 := by
  by_cases h : x = 0
  · rw [h, jPhys_origin]
  rw [jPhys_pos _ h, jham_zero]

theorem jPhys_injectVec (K : Type) [RCLike K] (f : V 4 → Ten ℝ) (x : V 4) :
    jPhys (fun y => injectVec K (f y)) x = injectVec K (jPhys f x) := by
  by_cases h : x = 0
  · rw [h, jPhys_origin, jPhys_origin, map_zero]
  rw [jPhys_pos _ h, jPhys_pos _ h, jham_injectVec]

theorem jPhys_star (f : V 4 → Ten K) (x : V 4) :
    jPhys (star f) x = star (jPhys f x) := by
  by_cases h : x = 0
  · rw [h, jPhys_origin, jPhys_origin, star_zero]
  rw [jPhys_pos _ h, jPhys_pos _ h, jham_star]

theorem jPhys_dilate (f : V 4 → Ten K) {r : ℝ} (hr : 0 < r) (x : V 4) :
    jPhys (fun y => f (r • y)) x = jPhys f (r • x) := by
  by_cases h : x = 0
  · rw [h, smul_zero, jPhys_origin, jPhys_origin]
  rw [jPhys_pos _ h, jPhys_pos _ (smul_ne_zero hr.ne' h), rad_smul, abs_of_pos hr]
  simpa only [zero_add] using jham_affine (rad x) f 0 r x

theorem jPhys_eq {f : V 4 → Ten K} {x : V 4} (h : x ≠ 0) (hf : ContDiffAt ℝ 2 f x)
    (d : DiffSlot) :
    (jPhys f x).part d = rad x ^ d.order • pds d.list f x := by
  rw [jPhys_pos _ h, jham_eq _ hf]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

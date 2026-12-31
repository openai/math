module

public import OAI.Analysis.AsymptoticField.Regular
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Computing strings of directional derivatives

`periodic_dirDerivWithin S v f x` applies the within-set derivative to `v`. `cds S vs` iterates this operator
(first list element = **outermost** derivative). We usually work at a point where the function
is regular on a neighborhood within S; `CDR` packages this with uniqueness. Most computation
rules (in that namespace) serve both `RegularOn` and `RegularAt` via their `.cdr` methods.

For single derivatives, see also the `chain_cd` tactic (`CDAt`). For higher derivatives,
especially of compositions, see also the jets API.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale]

/-! ## Without assuming regularity -/

section
variable {X Y : Type}
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {S : Set X} {x : X}

/-! ### Basic properties and congruence -/

section
variable (S) (f : X → Y)

theorem dirDerivWithin_zero_dir : dirDerivWithin S 0 f x = 0 := map_zero _

theorem dirDerivWithin_add_dir (v w : X) : dirDerivWithin S (v + w) f x =
    dirDerivWithin S v f x + dirDerivWithin S w f x := map_add _ _ _

theorem dirDerivWithin_neg_dir (v : X) :
    dirDerivWithin S (-v) f x = -dirDerivWithin S v f x := map_neg _ _

theorem dirDerivWithin_smul_dir (a : 𝓡) (v : X) :
    dirDerivWithin S (a • v) f x = a • dirDerivWithin S v f x := map_smul _ _ _

theorem dirDerivWithin_univ (v : X) : dirDerivWithin univ v f x =
    fderiv 𝓡 f x v := by rw [dirDerivWithin, fderivWithin_univ]

theorem cds_nil : cds S [] f = f := rfl

theorem cds_cons (v : X) (vs : List X) : cds S (v :: vs) f = dirDerivWithin S v (cds S vs f) := rfl

theorem cds_singleton (v : X) : cds S [v] f = dirDerivWithin S v f := rfl

theorem cds_append (vs ws : List X) : cds S (vs ++ ws) f = cds S vs (cds S ws f) := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, cds_cons, ih, cds_cons]

end

theorem dirDerivWithin_const (c : Y) (v : X) : dirDerivWithin S v (fun _ => c) x = 0 := by
  rw [dirDerivWithin, fderivWithin_fun_const]
  rfl

theorem cds_zero (vs : List X) : cds S vs (fun _ => (0 : Y)) x = 0 := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => rw [cds_cons, funext @ih, dirDerivWithin_const]

theorem cds_const (c : Y) {vs : List X} (hvs : vs ≠ []) : cds S vs (fun _ => c) x = 0 := by
  cases vs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton vs v =>
    have e : cds S [v] (fun _ => c) = fun _ => 0 := funext fun _ => dirDerivWithin_const ..
    rw [cds_append, e, cds_zero]

theorem dirDerivWithin_id (h : UniqueDiffWithinAt 𝓡 S x)
    (v : X) : dirDerivWithin S v (fun y => y) x = v := by
  change fderivWithin 𝓡 id S x v = v
  rw [fderivWithin_id h]
  rfl

theorem dirDerivWithin_id_univ (v : X) : dirDerivWithin univ v (fun y => y) x = v :=
  dirDerivWithin_id uniqueDiffWithinAt_univ _

theorem dirDerivWithin_one (f : 𝓡 → X) (s : Set 𝓡) (t : 𝓡) :
    dirDerivWithin s 1 f t = derivWithin f s t := rfl

section
variable {f g : X → Y}

theorem cds_congr_nhdsWithin (h : f =ᶠ[𝓝[S] x] g) (hx : x ∈ S) (vs : List X) :
    cds S vs f x = cds S vs g x := by
  suffices cds S vs f =ᶠ[𝓝[S] x] cds S vs g from this.self_of_nhdsWithin hx
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih.fderivWithin.fun_comp (fun (L : X →L[𝓡] Y) => L v)

theorem cds_congr (h : EqOn f g S) (hx : x ∈ S) (vs : List X) :
    cds S vs f x = cds S vs g x :=
  cds_congr_nhdsWithin (eventually_mem_nhdsWithin.mono fun _ hy => h hy) hx vs

private theorem cds_congr_both {s : Set X} (hs : S =ᶠ[𝓝 x] s) (h : f =ᶠ[𝓝 x] g) (vs : List X) :
    cds S vs f x = cds s vs g x := by
  induction vs generalizing x with
  | nil => exact h.eq_of_nhds
  | cons v vs ih =>
    have hh : cds S vs f =ᶠ[𝓝 x] cds s vs g := by
      filter_upwards [eventually_eventually_nhds.mpr hs, eventually_eventually_nhds.mpr h] using
        fun _ => ih
    rw [cds_cons, cds_cons, dirDerivWithin, dirDerivWithin,
      hh.fderivWithin_eq_of_nhds, fderivWithin_congr_set hs]

theorem cds_congr_nhds (h : f =ᶠ[𝓝 x] g) (vs : List X) :
    cds S vs f x = cds S vs g x :=
  cds_congr_both .rfl h vs

theorem cds_congr_set {s : Set X} (h : S =ᶠ[𝓝 x] s) (vs : List X) :
    cds S vs f x = cds s vs f x :=
  cds_congr_both h .rfl vs

theorem cds_of_mem_nhds (h : S ∈ 𝓝 x) (vs : List X) :
    cds S vs f x = cds univ vs f x :=
  cds_congr_set (eventuallyEqSet_univ.mpr h) vs

theorem cds_zero_near (h : ∀ᶠ y in 𝓝 x, f y = 0) (vs : List X) :
    cds univ vs f x = 0 :=
  (cds_congr_nhds (g := fun _ => 0) h vs).trans (cds_zero vs)

theorem dirDerivWithin_of_mem_nhds (h : S ∈ 𝓝 x) (v : X) :
    dirDerivWithin S v f x = dirDerivWithin univ v f x :=
  cds_of_mem_nhds h [v]

theorem dirDerivWithin_congr_near (h : f =ᶠ[𝓝 x] g) (v : X) :
    dirDerivWithin univ v f x = dirDerivWithin univ v g x :=
  cds_congr_nhds h [v]

end

theorem dirDerivWithin_congr_open {D : Set X} {x : X} {f g : X → Y}
    (ho : IsOpen D) (hx : x ∈ D) (h : EqOn f g D) (v : X) :
    dirDerivWithin univ v f x = dirDerivWithin univ v g x :=
  dirDerivWithin_congr_near (Filter.eventually_of_mem (ho.mem_nhds hx) h) v

/-! ### Single derivative: curves, affine changes -/

/-- Chain rule along a path. -/
theorem dirDerivWithin_along {S : Set X} {f : X → Y} {p : 𝓡 → X} {v : X} {T : Set 𝓡} {t : 𝓡}
    (hd : DifferentiableWithinAt 𝓡 f S (p t)) (hp : HasDerivWithinAt p v T t)
    (hs : MapsTo p T S) :
    HasDerivWithinAt (fun u => f (p u)) (dirDerivWithin S v f (p t)) T t :=
  hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hp hs

omit [Scale] in
theorem hasDerivWithinAt_timeGraph
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : 𝕜 → X} {v : X} {I : Set 𝕜} {t : 𝕜}
    (hp : HasDerivWithinAt p v I t) :
    HasDerivWithinAt (fun s => (s, p s)) (1, v) I t :=
  (hasDerivWithinAt_id t I).prodMk hp

section
variable {t : 𝓡} {f : 𝓡 → X} {v : X}

theorem deriv_as_dirDerivWithin (f : 𝓡 → X) : deriv f = dirDerivWithin univ 1 f :=
  funext fun _ => (dirDerivWithin_univ f 1).symm

theorem dirDerivWithin_as_smul_deriv (f : 𝓡 → X) (a t : 𝓡) :
    dirDerivWithin univ a f t = a • deriv f t := by
  rw [deriv_as_dirDerivWithin, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]

theorem dirDerivWithin_of_hasDerivAt (hf : HasDerivAt f v t) : dirDerivWithin univ 1 f t = v := by
  rw [← deriv_as_dirDerivWithin, hf.deriv]

theorem hasDerivAt_dirDerivWithin (hf : DifferentiableAt 𝓡 f t) :
    HasDerivAt f (dirDerivWithin univ 1 f t) t := by
  rw [← deriv_as_dirDerivWithin]
  exact hf.hasDerivAt

theorem hasDerivAt_dirDerivWithin_comp {g : X → Y} (hg : DifferentiableAt 𝓡 g (f t))
    (hf : HasDerivAt f v t) : HasDerivAt (fun s => g (f s)) (dirDerivWithin univ v g (f t)) t :=
  hasDerivWithinAt_univ.mp (dirDerivWithin_along hg.differentiableWithinAt hf.hasDerivWithinAt
    (mapsTo_univ ..))

end

theorem hasDerivAt_dirDerivWithin_line {f : X → Y} (hf : DifferentiableAt 𝓡 f x) (v : X) :
    HasDerivAt (fun s : 𝓡 => f (x + s • v)) (dirDerivWithin univ v f x) 0 := by
  rw [dirDerivWithin_univ]
  exact hf.hasFDerivAt.hasLineDerivAt v

theorem hasDerivAt_dirDerivWithin_left {f : 𝓡 × X → Y} {p : 𝓡 × X} (hf : DifferentiableAt 𝓡 f p) :
    HasDerivAt (fun s => f (s, p.2)) (dirDerivWithin univ (1, 0) f p) p.1 :=
  hasDerivAt_dirDerivWithin_comp (f := fun s => (s, p.2)) hf
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const ..))

theorem hasDerivAt_dirDerivWithin_right {f : X × 𝓡 → Y} {p : X × 𝓡} (hf : DifferentiableAt 𝓡 f p) :
    HasDerivAt (fun s => f (p.1, s)) (dirDerivWithin univ (0, 1) f p) p.2 :=
  hasDerivAt_dirDerivWithin_comp (f := fun s => (p.1, s)) hf
    ((hasDerivAt_const ..).prodMk (hasDerivAt_id' _))

theorem dirDerivWithin_add_const (f : X → Y) (a : Y) (v : X) :
    dirDerivWithin univ v (fun y => f y + a) x = dirDerivWithin univ v f x := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_add_const]

theorem dirDerivWithin_const_add (f : X → Y) (a : Y) (v : X) :
    dirDerivWithin univ v (fun y => a + f y) x = dirDerivWithin univ v f x := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_const_add]

theorem dirDerivWithin_sub_const (f : X → Y) (a : Y) (v : X) :
    dirDerivWithin univ v (fun y => f y - a) x = dirDerivWithin univ v f x := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_sub_const]

theorem dirDerivWithin_comp_add_right (f : X → Y) (a : X) (v : X) :
    dirDerivWithin univ v (fun y => f (y + a)) x = dirDerivWithin univ v f (x + a) := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_comp_add_right]

theorem dirDerivWithin_comp_add_left (f : X → Y) (a : X) (v : X) :
    dirDerivWithin univ v (fun y => f (a + y)) x = dirDerivWithin univ v f (a + x) := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_comp_add_left]

theorem cds_comp_add_right (f : X → Y) (a : X) (vs : List X) :
    cds univ vs (fun y => f (y + a)) x = cds univ vs f (x + a) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => rw [cds_cons, cds_cons, funext @ih, dirDerivWithin_comp_add_right]

theorem cds_comp_add_left (f : X → Y) (a : X) (vs : List X) :
    cds univ vs (fun y => f (a + y)) x = cds univ vs f (a + x) := by
  simpa only [add_comm a] using cds_comp_add_right (x := x) f a vs

theorem periodic_dirDerivWithin {f : X → Y} {v : X} (hf : Function.Periodic f v) (d : X) :
    Function.Periodic (dirDerivWithin univ d f) v := by
  intro x
  rw [← dirDerivWithin_comp_add_right, funext hf]

theorem dirDerivWithin_smul_post (f : X → Y) (a : 𝓡) (x v : X) :
    dirDerivWithin univ v (fun y => a • f y) x = a • dirDerivWithin univ v f x := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ]
  change fderiv 𝓡 (a • f) x v = _
  rw [fderiv_const_smul_field]
  rfl

theorem dirDerivWithin_on_affine (f : X → Y) (p : X) (b : 𝓡) (x v : X) :
    dirDerivWithin univ v (fun y => f (p + b • y)) x = b • dirDerivWithin univ v f (p + b • x) := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_comp_smul
    (f := fun z => f (p + z)), fderiv_comp_add_left]
  rfl

/-! ### Infinitesimal form of chord comparisons -/

section
variable {y v : X} {f g : X → Y} {A : ℝ}

theorem tendsto_line (x v : X) : Tendsto (fun t : 𝓡 => x + t • v) (𝓝 0) (𝓝 x) := by
  simpa only [zero_smul, add_zero] using
    ((show Tendsto (fun t : 𝓡 => t) (𝓝 0) (𝓝 0) from tendsto_id).smul_const v).const_add x

theorem dirDerivWithin_compare_ray_mul (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g y)
    (h : ∀ᶠ t : 𝓡 in 𝓝 0, ‖f (x + t • v) - f x‖ ≤ A * ‖g (y + t • v) - g y‖) :
    ‖dirDerivWithin univ v f x‖ ≤ A * ‖dirDerivWithin univ v g y‖ := by
  rw [dirDerivWithin_univ, dirDerivWithin_univ]
  apply le_of_tendsto_of_tendsto
    (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
    ((hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm.const_mul A)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  rw [norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem dirDerivWithin_compare_ray (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g y)
    (h : ∀ᶠ t : 𝓡 in 𝓝 0, ‖f (x + t • v) - f x‖ ≤ ‖g (y + t • v) - g y‖) :
    ‖dirDerivWithin univ v f x‖ ≤ ‖dirDerivWithin univ v g y‖ :=
  (dirDerivWithin_compare_ray_mul (A := 1) hf hg (by simpa only [one_mul])).trans_eq (one_mul _)

theorem dirDerivWithin_compare (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g x)
    (h : ∀ᶠ z in 𝓝 x, ‖f z - f x‖ ≤ ‖g z - g x‖) (v) :
    ‖dirDerivWithin univ v f x‖ ≤ ‖dirDerivWithin univ v g x‖ :=
  dirDerivWithin_compare_ray hf hg ((tendsto_line x v).eventually h)

theorem dirDerivWithin_compare_eq (hf : DifferentiableAt 𝓡 f x) (hg : DifferentiableAt 𝓡 g x)
    (h : ∀ᶠ z in 𝓝 x, ‖f z - f x‖ = ‖g z - g x‖) (v) :
    ‖dirDerivWithin univ v f x‖ = ‖dirDerivWithin univ v g x‖ :=
  le_antisymm (dirDerivWithin_compare hf hg (h.mono fun _ => le_of_eq) v)
    (dirDerivWithin_compare hg hf (h.mono fun _ => ge_of_eq) v)

/-- A homogeneous law for chords near a point gives the same law for infinitesimal lengths. -/
theorem dirDerivWithin_homogeneous (hf : DifferentiableAt 𝓡 f x) {p : X → ℝ}
    (hom : ∀ (t : 𝓡) z, p (t • z) = ‖t‖ * p z)
    (h : ∀ᶠ z in 𝓝 x, ‖f z - f x‖ = p (z - x)) (v) :
    ‖dirDerivWithin univ v f x‖ = p v := by
  rw [dirDerivWithin_univ]
  apply tendsto_nhds_unique_of_eventuallyEq
    (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm tendsto_const_nhds
  filter_upwards [((tendsto_line x v).mono_left nhdsWithin_le_nhds).eventually h,
    self_mem_nhdsWithin] with t ht tn
  rw [norm_smul, ht, add_sub_cancel_left, hom, norm_inv,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr tn)]

end

end

/-! ## Regular functions -/

variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀]
variable [Model Y Y₀]
variable [Model Z Z₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

section
variable {S : Set X} {T : Set Y} {x : X}

/-! ### Local regularity within the set -/

/-- Context for computing cds. `hf.cdr` for RegAt, `hf.cdr hs hx` for RegOn. -/
structure CDR (f : X → Y) (S : Set X) (x : X) : Prop where
  unique : UniqueDiffOn 𝓡 S
  mem : x ∈ S
  reg : ∃ U, IsOpen U ∧ x ∈ U ∧ RegularOn f (S ∩ U)

section
variable {f g : X → Y}

theorem RegularOn.cdr (hf : RegularOn f S) (hS : UniqueDiffOn 𝓡 S) (hx : x ∈ S) :
    CDR f S x :=
  ⟨hS, hx, univ, isOpen_univ, trivial, hf.mono inter_subset_left⟩

theorem RegularAt.cdr (hf : RegularAt f x) : CDR f univ x := by
  obtain ⟨U, ho, hx, hf⟩ := hf
  exact ⟨uniqueDiffOn_univ, trivial, U, ho, hx, hf.mono inter_subset_right⟩

theorem RegularOn.gcd {f : X → Y} (hf : Regular f) (v) :
    Regular (AsymptoticField.dirDerivWithin univ v f) := hf.cd uniqueDiffOn_univ v

theorem RegularOn.gcdr {f : X → Y} (hf : Regular f) {x} :
    CDR f univ x := hf.cdr uniqueDiffOn_univ (mem_univ x)

theorem CDR.congr (hf : CDR f S x) (h : g =ᶠ[𝓝[S] x] f) : CDR g S x := by
  obtain ⟨U, ho, hx, hr⟩ := hf.reg
  obtain ⟨V, hs, hv, hxv⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨hf.unique, hf.mem, U ∩ V, ho.inter hv, ⟨hx, hxv⟩,
    (hr.mono (inter_subset_inter_right S inter_subset_left)).congr fun _ hy =>
      hs hy.2.2 hy.1⟩

theorem CDR.eventually (hf : CDR f S x) : ∀ᶠ y in 𝓝[S] x, CDR f S y := by
  obtain ⟨U, ho, hx, hr⟩ := hf.reg
  exact eventually_nhdsWithin_iff.mpr ((ho.eventually_mem hx).mono fun _ hy hys =>
    ⟨hf.unique, hys, U, ho, hy, hr⟩)

theorem CDR.diff (hf : CDR f S x) : DifferentiableWithinAt 𝓡 f S x := by
  obtain ⟨U, ho, hx, hr⟩ := hf.reg
  exact (differentiableWithinAt_inter (ho.mem_nhds hx)).mp (hr.diff x ⟨hf.mem, hx⟩)

theorem CDR.cd' (hf : CDR f S x) (v : X) : CDR (dirDerivWithin S v f) S x := by
  obtain ⟨U, ho, hx, hr⟩ := hf.reg
  refine ⟨hf.unique, hf.mem, U, ho, hx, (hr.cd (hf.unique.inter ho) v).congr fun y hy => ?_⟩
  rw [dirDerivWithin, dirDerivWithin, fderivWithin_inter (ho.mem_nhds hy.2)]

theorem CDR.cds' (hf : CDR f S x) (vs : List X) : CDR (cds S vs f) S x := by
  induction vs with
  | nil => exact hf
  | cons v _ ih => exact ih.cd' v

private theorem CDR.has (hf : CDR f S x) :
    HasFDerivWithinAt f (fderivWithin 𝓡 f S x) S x :=
  hf.diff.hasFDerivWithinAt

private theorem read_dirDerivWithin (hs : UniqueDiffWithinAt 𝓡 S x) {L : X →L[𝓡] Y}
    (v : X) (h : HasFDerivWithinAt f L S x) : dirDerivWithin S v f x = L v :=
  DFunLike.congr_fun (h.fderivWithin hs) v

private theorem read_cd' (hs : UniqueDiffOn 𝓡 S) (hx : x ∈ S) {L : X →L[𝓡] Y}
    (v : X) (h : HasFDerivWithinAt g L S x) (he : f =ᶠ[𝓝[S] x] g) :
    dirDerivWithin S v f x = L v :=
  read_dirDerivWithin (hs _ hx) v (h.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx))

end

namespace CDR
variable {f g : X → Y}

/-! ### Chain rule and affine changes to the input -/

theorem dirDerivWithin_comp {g : Y → Z} (hg : CDR g T (f x)) (hf : CDR f S x)
    (hm : MapsTo f S T) (v : X) :
    dirDerivWithin S v (fun y => g (f y)) x = dirDerivWithin T (dirDerivWithin S v f x) g (f x) :=
  read_dirDerivWithin (hf.unique _ hf.mem) v (hg.has.comp x hf.has hm)

theorem dirDerivWithin_after {g : Y → Z} (hg : CDR g univ (f x)) (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun y => g (f y)) x = dirDerivWithin univ (dirDerivWithin S v f x) g (f x) :=
  hg.dirDerivWithin_comp hf (mapsTo_univ ..) _

/-- Precomposition by a map with constant derivative takes an especially simple form,
since directions map to constant directions. Only its first derivative is needed. -/
theorem cds_comp_linear {φ : X → Y} {L : X →L[𝓡] Y} {g : Y → Z}
    (hg : CDR g T (φ x))
    (h : ∀ᶠ y in 𝓝[S] x, φ y ∈ T ∧ HasFDerivWithinAt φ L S y)
    (hS : UniqueDiffOn 𝓡 S) (hx : x ∈ S) (vs : List X) :
    cds S vs (fun y => g (φ y)) x = cds T (vs.map L) g (φ x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have hd := (h.self_of_nhdsWithin hx).2
    have ht : Tendsto φ (𝓝[S] x) (𝓝[T] φ x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hd.continuousWithinAt, h.mono fun _ e => e.1⟩
    have hc := (hg.cds' (vs.map L)).has.comp_of_tendsto x hd ht
    refine read_cd' hS hx v hc ?_
    filter_upwards [ht.eventually hg.eventually, eventually_eventually_nhdsWithin.mpr h,
      eventually_mem_nhdsWithin] with y hg h hy
    exact ih hg h hy

theorem cds_comp_affine (a : Y) (L : X →L[𝓡] Y) {g : Y → Z}
    (hg : CDR g univ (a + L x)) (vs : List X) :
    cds univ vs (fun y => g (a + L y)) x = cds univ (vs.map L) g (a + L x) := by
  exact cds_comp_linear (φ := fun y => a + L y) hg
    (Eventually.of_forall fun _ => ⟨trivial, L.hasFDerivWithinAt.const_add a⟩)
    uniqueDiffOn_univ trivial vs

theorem cds_comp_clm (L : X →L[𝓡] Y) {g : Y → Z} (hg : CDR g univ (L x))
    (vs : List X) : cds univ vs (fun y => g (L y)) x = cds univ (vs.map L) g (L x) :=
  cds_comp_linear (φ := L) hg
    (.of_forall fun _ => ⟨trivial, L.hasFDerivWithinAt⟩) uniqueDiffOn_univ trivial vs

/-- Method form of `cds_comp_add_left`, inferring function and site from regularity. -/
theorem cds_after_const_add (a : X) {g : X → Z} (_hg : CDR g univ (a + x))
    (vs : List X) : cds univ vs (fun y => g (a + y)) x = cds univ vs g (a + x) :=
  cds_comp_add_left g a vs

theorem cds_of_subset (hf : CDR f S x) {s : Set X} (hs : UniqueDiffOn 𝓡 s)
    (h : s ⊆ S) (hx : x ∈ s) (vs : List X) :
    cds s vs f x = cds S vs f x := by
  have he : ∀ᶠ y in 𝓝[s] x, id y ∈ S ∧ HasFDerivWithinAt id (.id 𝓡 X) s y :=
    eventually_mem_nhdsWithin.mono fun _ hy => ⟨h hy, hasFDerivWithinAt_id ..⟩
  simpa using cds_comp_linear (φ := id) hf he hs hx vs

/-! ### Products, linear operations on the output -/

theorem cds_clm (hf : CDR f S x) (L : Y →L[𝓡] Z) (vs : List X) :
    cds S vs (fun y => L (f y)) x = L (cds S vs f x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    have hd := L.hasFDerivAt.comp_hasFDerivWithinAt x (hf.cds' vs).has
    exact read_cd' hf.unique hf.mem v hd (hf.eventually.mono fun _ => ih)

theorem dirDerivWithin_clm (hf : CDR f S x) (L : Y →L[𝓡] Z) (v : X) :
    dirDerivWithin S v (fun y => L (f y)) x = L (dirDerivWithin S v f x) :=
  cds_clm hf _ [v]

theorem cds_fst {f : X → Y × Z} (hf : CDR f S x) (vs : List X) :
    cds S vs (fun y => (f y).1) x = (cds S vs f x).1 :=
  hf.cds_clm (.fst ..) vs

theorem dirDerivWithin_fst {f : X → Y × Z} (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun y => (f y).1) x = (dirDerivWithin S v f x).1 :=
  cds_fst hf [v]

theorem cds_snd {f : X → Y × Z} (hf : CDR f S x) (vs : List X) :
    cds S vs (fun y => (f y).2) x = (cds S vs f x).2 :=
  hf.cds_clm (.snd ..) vs

theorem dirDerivWithin_snd {f : X → Y × Z} (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun y => (f y).2) x = (dirDerivWithin S v f x).2 :=
  cds_snd hf [v]

theorem prod {g : X → Z} (hf : CDR f S x) (hg : CDR g S x) :
    CDR (fun y => (f y, g y)) S x := by
  obtain ⟨U, hu, hxu, hfu⟩ := hf.reg
  obtain ⟨V, hv, hxv, hgv⟩ := hg.reg
  exact ⟨hf.unique, hf.mem, U ∩ V, hu.inter hv, ⟨hxu, hxv⟩,
    (hfu.mono (inter_subset_inter_right S inter_subset_left)).prod
    (hgv.mono (inter_subset_inter_right S inter_subset_right))⟩

theorem cds_prod {g : X → Z} (hf : CDR f S x) (hg : CDR g S x) (vs : List X) :
    cds S vs (fun y => (f y, g y)) x = (cds S vs f x, cds S vs g x) :=
  Prod.ext ((hf.prod hg).cds_fst vs).symm ((hf.prod hg).cds_snd vs).symm

theorem dirDerivWithin_prod {g : X → Z} (hf : CDR f S x) (hg : CDR g S x) (v : X) :
    dirDerivWithin S v (fun y => (f y, g y)) x = (dirDerivWithin S v f x, dirDerivWithin S v g x) :=
  cds_prod hf hg [v]

private theorem cds_pair (hf : CDR f S x) (hg : CDR g S x) (L : Y × Y →L[𝓡] Y) (vs : List X) :
    cds S vs (fun y => L (f y, g y)) x = L (cds S vs f x, cds S vs g x) := by
  rw [(hf.prod hg).cds_clm, hf.cds_prod hg]

theorem cds_add (hf : CDR f S x) (hg : CDR g S x) (vs : List X) :
    cds S vs (fun y => f y + g y) x = cds S vs f x + cds S vs g x :=
  hf.cds_pair hg (ContinuousLinearMap.fst 𝓡 Y Y + ContinuousLinearMap.snd 𝓡 Y Y) vs

theorem dirDerivWithin_add (hf : CDR f S x) (hg : CDR g S x) (v : X) :
    dirDerivWithin S v (fun y => f y + g y) x = dirDerivWithin S v f x + dirDerivWithin S v g x :=
  cds_add hf hg [v]

theorem cds_neg (hf : CDR f S x) (vs : List X) :
    cds S vs (fun y => -f y) x = -cds S vs f x :=
  hf.cds_clm (-ContinuousLinearMap.id 𝓡 Y) vs

theorem dirDerivWithin_neg (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun y => -f y) x = -dirDerivWithin S v f x :=
  cds_neg hf [v]

theorem cds_sub (hf : CDR f S x) (hg : CDR g S x) (vs : List X) :
    cds S vs (fun y => f y - g y) x = cds S vs f x - cds S vs g x :=
  hf.cds_pair hg (ContinuousLinearMap.fst 𝓡 Y Y - ContinuousLinearMap.snd 𝓡 Y Y) vs

theorem dirDerivWithin_sub (hf : CDR f S x) (hg : CDR g S x) (v : X) :
    dirDerivWithin S v (fun y => f y - g y) x = dirDerivWithin S v f x - dirDerivWithin S v g x :=
  cds_sub hf hg [v]

theorem cds_const_smul (hf : CDR f S x) (c : 𝓡) (vs : List X) :
    cds S vs (fun y => c • f y) x = c • cds S vs f x :=
  hf.cds_clm (c • ContinuousLinearMap.id 𝓡 Y) vs

theorem dirDerivWithin_const_smul (hf : CDR f S x) (c : 𝓡) (v : X) :
    dirDerivWithin S v (fun y => c • f y) x = c • dirDerivWithin S v f x :=
  cds_const_smul hf _ [v]

theorem dirDerivWithin_smul {f : X → 𝓡} (hf : CDR f S x) (hg : CDR g S x) (v : X) :
    dirDerivWithin S v (fun y => f y • g y) x =
      dirDerivWithin S v f x • g x + f x • dirDerivWithin S v g x :=
  (read_dirDerivWithin (hf.unique _ hf.mem) v (hf.has.smul hg.has)).trans (add_comm ..)

section
variable {ι : Type} {A : ι → Type} {A₀ : ι → ℕ → Type} [∀ j, Model (A j) (A₀ j)]
variable [Fintype ι] [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace 𝓡 (A j)]

private theorem pi' {f : X → ∀ j, A j} (hf : ∀ j, CDR (fun y => f y j) S x) (i : ι) :
    CDR f S x := by
  choose U ho hx hr using fun j => (hf j).reg
  exact ⟨(hf i).unique, (hf i).mem, ⋂ j, U j, isOpen_iInter_of_finite ho, mem_iInter.mpr hx,
    .pi fun j => (hr j).mono (inter_subset_inter_right S (iInter_subset U j))⟩

theorem cds_apply {f : X → ∀ j, A j} (hf : CDR f S x) (j : ι) (vs : List X) :
    cds S vs (fun y => f y j) x = cds S vs f x j :=
  hf.cds_clm (.proj j) vs

theorem dirDerivWithin_apply {f : X → ∀ j, A j} (hf : CDR f S x) (j : ι) (v : X) :
    dirDerivWithin S v (fun y => f y j) x = dirDerivWithin S v f x j :=
  cds_apply hf _ [v]

theorem cds_pi {f : X → ∀ j, A j}
    (hf : ∀ j, CDR (fun y => f y j) S x) (vs : List X) :
    cds S vs (fun y => fun j => f y j) x = fun j => cds S vs (fun y => f y j) x :=
  funext fun j => ((pi' hf j).cds_apply j vs).symm

theorem dirDerivWithin_pi {f : X → ∀ j, A j}
    (hf : ∀ j, CDR (fun y => f y j) S x) (v : X) :
    dirDerivWithin S v (fun y => fun j => f y j) x = fun j => dirDerivWithin S v (fun y => f y j) x :=
  cds_pi hf [v]

end

/-! ### Scalar algebra -/

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}
attribute [local instance] colNormedAlgebra

theorem dirDerivWithin_mul (hf : CDR f S x) (hg : CDR g S x) (v : X) :
    dirDerivWithin S v (fun y => f y * g y) x =
      dirDerivWithin S v f x * g x + f x * dirDerivWithin S v g x := by
  rw [mul_comm _ (g x), add_comm]
  exact read_dirDerivWithin (hf.unique _ hf.mem) v (hf.has.mul hg.has)

theorem dirDerivWithin_pow (hf : CDR f S x) (n : ℕ) (v : X) :
    dirDerivWithin S v (fun y => f y ^ n) x = n * f x ^ (n - 1) * dirDerivWithin S v f x := by
  rw [← nsmul_eq_mul]
  exact read_dirDerivWithin (hf.unique _ hf.mem) v (hf.has.pow n)

theorem dirDerivWithin_inv (hf : CDR f S x) (hne : f x ≠ 0) (v : X) :
    dirDerivWithin S v (fun y => (f y)⁻¹) x = -(dirDerivWithin S v f x / f x ^ 2) := by
  have h := (hasFDerivAt_inv' hne).comp_hasFDerivWithinAt x hf.has
  refine (read_dirDerivWithin (hf.unique _ hf.mem) v h).trans ?_
  change -((f x)⁻¹ * dirDerivWithin S v f x * (f x)⁻¹) = _
  ring

theorem dirDerivWithin_div (hf : CDR f S x) (hg : CDR g S x) (hne : g x ≠ 0) (v : X) :
    dirDerivWithin S v (fun y => f y / g y) x =
      (dirDerivWithin S v f x * g x - f x * dirDerivWithin S v g x) / g x ^ 2 := by
  simp only [div_eq_mul_inv]
  have h := hf.has.mul ((hasFDerivAt_inv' hne).comp_hasFDerivWithinAt x hg.has)
  refine (read_dirDerivWithin (hf.unique _ hf.mem) v h).trans ?_
  change f x * -((g x)⁻¹ * dirDerivWithin S v g x * (g x)⁻¹) + (g x)⁻¹ * dirDerivWithin S v f x = _
  field_simp
  ring

theorem cds_const_mul (hf : CDR f S x) (c : Col 𝕜) (vs : List X) :
    cds S vs (fun y => c * f y) x = c * cds S vs f x :=
  hf.cds_clm (ContinuousLinearMap.mul 𝓡 _ c) vs

theorem dirDerivWithin_const_mul (hf : CDR f S x) (c : Col 𝕜) (v : X) :
    dirDerivWithin S v (fun y => c * f y) x = c * dirDerivWithin S v f x :=
  cds_const_mul hf _ [v]

end

theorem cds_star {f : X → 𝓒} (hf : CDR f S x) (vs : List X) :
    cds S vs (fun y => star (f y)) x = star (cds S vs f x) :=
  hf.cds_clm dcStarCLM vs

theorem dirDerivWithin_star {f : X → 𝓒} (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun y => star (f y)) x = star (dirDerivWithin S v f x) :=
  cds_star hf [v]

theorem cds_ofReal {f : X → 𝓡} (hf : CDR f S x) (vs : List X) :
    cds S vs (fun y => (f y : 𝓒)) x = cOfReal (cds S vs f x) :=
  hf.cds_clm cOfRealCLM vs

theorem dirDerivWithin_ofReal {f : X → 𝓡} (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun y => (f y : 𝓒)) x = cOfReal (dirDerivWithin S v f x) :=
  cds_ofReal hf [v]

theorem dirDerivWithin_wave {f : X → 𝓡} (hf : CDR f S x) (v : X) :
    dirDerivWithin S v (fun y => wave (f y)) x = cI * dirDerivWithin S v f x * wave (f x) := by
  rw [mul_comm cI, mul_assoc, ← Algebra.smul_def]
  exact read_dirDerivWithin (hf.unique _ hf.mem) v
    ((hasDerivAt_wave _).hasFDerivAt.comp_hasFDerivWithinAt x hf.has)

end CDR

/-! ### Finite sums and linearity in direction -/

theorem cds_sum {ι : Type} {s : Finset ι} {f : ι → X → Y}
    (hf : ∀ i ∈ s, CDR (f i) S x) (vs : List X) :
    cds S vs (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, cds S vs (f i) x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp only [Finset.sum_empty]
    exact cds_zero vs
  -- Package as one Pi-valued map and one linear map.
  let F (y : X) (i : s) := f i y
  let L : (s → Y) →L[𝓡] Y := ∑ i ∈ s.attach, ContinuousLinearMap.proj i
  have hL (g : ι → Y) : L (fun i => g i) = ∑ i ∈ s, g i :=
    (sum_apply ..).trans (s.sum_attach _)
  have hr (j : s) : CDR (fun y => F y j) S x := hf _ j.property
  have h : (fun y => ∑ i ∈ s, f i y) = fun y => L (F y) :=
    funext fun y => (hL (fun i => f i y)).symm
  rw [h, (CDR.pi' hr ⟨i, hi⟩).cds_clm, CDR.cds_pi hr]
  exact hL (fun i => cds S vs (f i) x)

theorem dirDerivWithin_sum {ι : Type} {s : Finset ι} {f : ι → X → Y}
    (hf : ∀ i ∈ s, CDR (f i) S x) (v : X) :
    dirDerivWithin S v (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dirDerivWithin S v (f i) x :=
  cds_sum hf [v]

namespace CDR

variable {f : X → Y}

theorem cds_add_dir (hf : CDR f S x) (vs ws : List X) (v w : X) :
    cds S (vs ++ (v + w) :: ws) f x =
      cds S (vs ++ v :: ws) f x + cds S (vs ++ w :: ws) f x := by
  simp only [cds_append]
  rw [← (hf.cds' (v :: ws)).cds_add (hf.cds' (w :: ws))]
  exact cds_congr (fun _ _ => dirDerivWithin_add_dir ..) hf.mem vs

theorem cds_smul_dir (hf : CDR f S x) (vs ws : List X) (c : 𝓡) (v : X) :
    cds S (vs ++ (c • v) :: ws) f x = c • cds S (vs ++ v :: ws) f x := by
  simp only [cds_append]
  rw [← (hf.cds' (v :: ws)).cds_const_smul]
  exact cds_congr (fun _ _ => dirDerivWithin_smul_dir ..) hf.mem vs

theorem cds_smul_dirs (hf : CDR f S x) (vs : List X) (c : 𝓡) :
    cds S (vs.map (c • ·)) f x = c ^ vs.length • cds S vs f x := by
  induction vs using List.reverseRecOn generalizing f with
  | nil => simp
  | append_singleton vs v ih =>
    rw [List.map_append, List.map_singleton, hf.cds_smul_dir, cds_append, cds_append,
      ih (hf.cds' [v]), ← mul_smul, List.length_append, List.length_singleton, pow_succ']

end CDR

/-! ### Restricting to slices of a family

See `Chain` for more (in particular unrestricted slices). -/

variable {U : Set (X × Y)}
variable {f : X × Y → Z} {y : Y}

theorem CDR.sliceLeft (hf : CDR f U (x, y)) (hs : UniqueDiffOn 𝓡 S)
    (hx : x ∈ S) (h : ∀ᶠ z in 𝓝[S] x, (z, y) ∈ U) (vs : List X) :
    cds S vs (fun z => f (z, y)) x = cds U (vs.map fun v => (v, 0)) f (x, y) :=
  hf.cds_comp_linear (φ := fun z => (z, y)) (L := .inl 𝓡 X Y)
    (h.mono fun _ hz => ⟨hz, (hasFDerivAt_prodMk_left ..).hasFDerivWithinAt⟩) hs hx vs

theorem CDR.sliceRight (hf : CDR f U (x, y)) (ht : UniqueDiffOn 𝓡 T)
    (hy : y ∈ T) (h : ∀ᶠ z in 𝓝[T] y, (x, z) ∈ U) (ws : List Y) :
    cds T ws (fun z => f (x, z)) y = cds U (ws.map fun w => (0, w)) f (x, y) :=
  hf.cds_comp_linear (φ := fun z => (x, z)) (L := .inr 𝓡 X Y)
    (h.mono fun _ hz => ⟨hz, (hasFDerivAt_prodMk_right ..).hasFDerivWithinAt⟩) ht hy ws

end

/-! ### Joint regularity of slice derivatives

We only need good sets in the differentiated variable. This is useful
e.g. for paths with discrete labels, or on possibly-degenerate time
intervals × space. -/

variable {f : X × Y → Z} {S : Set (X × Y)} {U : Set X} {V : Set Y}

namespace RegularOn

private theorem sliceDirWith_left {v : X × Y → X} (hf : RegularOn f S) (hv : RegularOn v S)
    (h : ∀ p ∈ S, UniqueDiffWithinAt 𝓡 U p.1 ∧ ∀ᶠ z in 𝓝[U] p.1, (z, p.2) ∈ S) :
    RegularOn (fun p => AsymptoticField.dirDerivWithin U (v p) (fun z => f (z, p.2)) p.1) S := by
  intro n
  obtain ⟨-, D, hd, hr⟩ := hf (n + 1)
  refine (hr.comp (RegularUpToOn.id.prod ((hv n).prod (.const 0)))
    (fun _ hp => ⟨hp, trivial⟩)).congr ?_
  rintro ⟨x, y⟩ hp
  obtain ⟨hu, hy⟩ := h (x, y) hp
  -- Even if D is noncanonical, in the (v,0) direction it gives the slice derivative.
  have ht : Tendsto (fun z => (z, y)) (𝓝[U] x) (𝓝[S] (x, y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_id.prodMk_nhds continuousWithinAt_const, hy⟩
  exact read_dirDerivWithin hu (v (x, y)) ((hd _ hp).comp_of_tendsto (f := fun z => (z, y)) x
    (hasFDerivAt_prodMk_left x y).hasFDerivWithinAt ht)

private theorem sliceCdsWith_left (hf : RegularOn f S)
    (h : ∀ p ∈ S, UniqueDiffWithinAt 𝓡 U p.1 ∧ ∀ᶠ z in 𝓝[U] p.1, (z, p.2) ∈ S)
    (vs : List X) :
    RegularOn (fun p => AsymptoticField.cds U vs (fun z => f (z, p.2)) p.1) S := by
  induction vs with
  | nil => exact hf
  | cons v _ ih => exact ih.sliceDirWith_left (.const v) h

theorem sliceDir_left {v : X × Y → X} (hf : RegularOn f S) (hv : RegularOn v S)
    (h : ∀ p ∈ S, ∀ᶠ z in 𝓝 p.1, (z, p.2) ∈ S) :
    RegularOn (fun p => AsymptoticField.dirDerivWithin univ (v p) (fun z => f (z, p.2)) p.1) S :=
  hf.sliceDirWith_left hv fun p hp => ⟨uniqueDiffWithinAt_univ,
    (h p hp).filter_mono nhdsWithin_le_nhds⟩

theorem sliceCds_left (hf : RegularOn f S)
    (h : ∀ p ∈ S, ∀ᶠ z in 𝓝 p.1, (z, p.2) ∈ S) (vs : List X) :
    RegularOn (fun p => AsymptoticField.cds univ vs (fun z => f (z, p.2)) p.1) S :=
  hf.sliceCdsWith_left (fun p hp => ⟨uniqueDiffWithinAt_univ,
    (h p hp).filter_mono nhdsWithin_le_nhds⟩) vs

private theorem pre_swap (hf : RegularOn f S) :
    RegularOn (fun p => f (p.2, p.1)) (Prod.swap ⁻¹' S) :=
  hf.comp (id.snd.prod id.fst) fun _ hp => hp

theorem sliceDir_right {v : X × Y → Y} (hf : RegularOn f S) (hv : RegularOn v S)
    (h : ∀ p ∈ S, ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ S) :
    RegularOn (fun p => AsymptoticField.dirDerivWithin univ (v p) (fun y => f (p.1, y)) p.2) S :=
  (hf.pre_swap.sliceDir_left hv.pre_swap (fun p hp => h p.swap hp)).pre_swap

theorem sliceCds_right (hf : RegularOn f S)
    (h : ∀ p ∈ S, ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ S) (ws : List Y) :
    RegularOn (fun p => AsymptoticField.cds univ ws (fun z => f (p.1, z)) p.2) S :=
  (hf.pre_swap.sliceCds_left (fun p hp => h p.swap hp) ws).pre_swap

theorem sliceCds_left_open (hf : RegularOn f S) (hs : IsOpen S) (vs : List X) :
    RegularOn (fun p => AsymptoticField.cds univ vs (fun z => f (z, p.2)) p.1) S :=
  hf.sliceCds_left (fun _ hp =>
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hs.mem_nhds hp)) vs

theorem sliceCds_right_open (hf : RegularOn f S) (hs : IsOpen S) (ws : List Y) :
    RegularOn (fun p => AsymptoticField.cds univ ws (fun z => f (p.1, z)) p.2) S :=
  hf.sliceCds_right (fun _ hp =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hs.mem_nhds hp)) ws

theorem sliceCds_left_prod (hf : RegularOn f (U ×ˢ V)) (hu : IsOpen U) (vs : List X) :
    RegularOn (fun p => AsymptoticField.cds univ vs (fun z => f (z, p.2)) p.1) (U ×ˢ V) :=
  hf.sliceCds_left (fun _ hp => (hu.eventually_mem hp.1).mono fun _ hz => ⟨hz, hp.2⟩) vs

theorem sliceCds_right_prod (hf : RegularOn f (U ×ˢ V)) (hv : IsOpen V) (ws : List Y) :
    RegularOn (fun p => AsymptoticField.cds univ ws (fun z => f (p.1, z)) p.2) (U ×ˢ V) :=
  hf.sliceCds_right (fun _ hp => (hv.eventually_mem hp.2).mono fun _ hz => ⟨hp.1, hz⟩) ws

theorem sliceCds_left_with (hf : RegularOn f (U ×ˢ V)) (hu : UniqueDiffOn 𝓡 U) (vs : List X) :
    RegularOn (fun p => AsymptoticField.cds U vs (fun z => f (z, p.2)) p.1) (U ×ˢ V) :=
  hf.sliceCdsWith_left (fun _ hp => ⟨hu _ hp.1,
    eventually_nhdsWithin_of_forall fun _ hz => ⟨hz, hp.2⟩⟩) vs

end RegularOn
end AsymptoticField

end

end OAI.Analysis

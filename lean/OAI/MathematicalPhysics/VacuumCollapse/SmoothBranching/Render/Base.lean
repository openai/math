module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs

/-!
# Base definitions for spacetime rendering

Fields on the spacetime cylinder, and products of such fields, used for
the nonlinear correction in the C-method. See in particular Ma2, Zb and
the companion C chapter. We reuse this organization in related arguments,
e.g. with a brightness field in building the initial cycles.

* `region` is where the metric must solve the equations. The error allowed
  in a global solve is a cap-supported stress.
* Dilation acts componentwise on all the fields; all unknowns and coefficients
  are already normalized so we use dilation weight zero.
* Launch and brightness fields are represented using an angular slot in
  ambient momentum space.
* Fields are extended by zero into the puncture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Cyl

/-- Includes metrics and normalized stresses. -/
abbrev Tensor := Fabric

/-- Includes cap divergence and gauge commands. -/
abbrev VField := V 4 → V 4

abbrev Launch := V 3 → V 3 → ℝ
abbrev Light := V 4 → V 3 → ℝ

/-- Metric, signed root launch. -/
abbrev Seed := Tensor × Launch

/-- Gauge auxiliary. -/
abbrev Block := Mat 4 4 × Mat 10 10 × Mat 4 10
abbrev BlockField := V 4 → Block

/-- Seed, cap stress, gauge auxiliary fields. -/
abbrev Data := Seed × Tensor × BlockField

/-- Corrections/variations of seed, cap stress; gauge command. -/
abbrev Ctrl := Seed × Tensor × VField

/-- Residuals: stress and cap divergence. -/
abbrev Force := Tensor × VField

/-- Latitude cutoff (lower `α` gives larger cap), and whether using gas.
In vacuum mode the launch slot is always set to zero. -/
structure Mode where
  α : ℝ
  gas : Bool

def vacMode (α : ℝ) : Mode := ⟨α, false⟩
def gasMode (α : ℝ) : Mode := ⟨α, true⟩

/-! ## Dilation -/

class Dilate (E : Type*) [AddCommGroup E] [Module ℝ E] where
  dilate : ℝ → E →ₗ[ℝ] E
  dilate_one : ∀ x, dilate 1 x = x
  dilate_mul : ∀ a b x, dilate (a * b) x = dilate a (dilate b x)

export Dilate (dilate dilate_one dilate_mul)
attribute [simp] dilate_one

section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {n : ℕ}

instance : Dilate (V n → E) where
  dilate a := {
    toFun := fun f x => f (a • x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  dilate_one f := by
    funext x
    change f (1 • x) = f x
    rw [one_smul]
  dilate_mul a b f := by
    funext x
    change f ((a * b) • x) = f (b • a • x)
    rw [mul_comm, mul_smul]

theorem dilate_apply (a : ℝ) (f : V n → E) (x : V n) : dilate a f x = f (a • x) := rfl

variable [Dilate E] [Dilate F]

instance : Dilate (E × F) where
  dilate a := LinearMap.prodMap (dilate a) (dilate a)
  dilate_one x := Prod.ext (dilate_one x.1) (dilate_one x.2)
  dilate_mul a b x := Prod.ext (dilate_mul a b x.1) (dilate_mul a b x.2)

@[simp] theorem dilate_fst (a : ℝ) (x : E × F) : (dilate a x).1 = dilate a x.1 := rfl
@[simp] theorem dilate_snd (a : ℝ) (x : E × F) : (dilate a x).2 = dilate a x.2 := rfl

theorem dilate_comm (a b : ℝ) (x : E) : dilate a (dilate b x) = dilate b (dilate a x) := by
  rw [← dilate_mul, mul_comm, dilate_mul]

def scroll (j : ℤ) : E →ₗ[ℝ] E := dilate (2 ^ j)

omit [Dilate E] in
theorem scroll_field (j : ℤ) : scroll (E := V n → E) j = recenter j := rfl

omit [Dilate E] in
theorem scroll_apply (j : ℤ) (f : V n → E) (x : V n) : scroll j f x = f (dy j x) := rfl

@[simp] theorem scroll_fst (j : ℤ) (x : E × F) : (scroll j x).1 = scroll j x.1 := rfl
@[simp] theorem scroll_snd (j : ℤ) (x : E × F) : (scroll j x).2 = scroll j x.2 := rfl

@[simp] theorem scroll_zero (x : E) : scroll 0 x = x := by rw [scroll, zpow_zero, dilate_one]

theorem scroll_add (j k : ℤ) (x : E) : scroll (j + k) x = scroll j (scroll k x) := by
  simp only [scroll, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), dilate_mul]

theorem scroll_comm (j k : ℤ) (x : E) : scroll j (scroll k x) = scroll k (scroll j x) :=
  dilate_comm ..

@[simp] theorem scroll_neg_scroll (j : ℤ) (x : E) : scroll (-j) (scroll j x) = x := by
  rw [← scroll_add, neg_add_cancel, scroll_zero]

@[simp] theorem scroll_scroll_neg (j : ℤ) (x : E) : scroll j (scroll (-j) x) = x := by
  rw [← scroll_add, add_neg_cancel, scroll_zero]

theorem scroll_mul_of_fixed {j : ℤ} {x : E} (h : scroll j x = x) (k : ℤ) :
    scroll (k * j) x = x := by
  induction k using Int.induction_on with
  | zero => rw [zero_mul, scroll_zero]
  | succ k ih => rw [add_mul, one_mul, scroll_add, h, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_mul, neg_one_mul, scroll_add]
    conv_lhs => arg 2; rw [← h, scroll_neg_scroll]
    exact ih

/-! ## Echo and continuous self-similarity -/

def Loops (p : ℕ) (x : E) : Prop := scroll p x = x

def IsCSS (x : E) : Prop := ∀ a : ℝ, 0 < a → dilate a x = x

variable {x y : E} {p : ℕ}

omit [Dilate E] in
theorem loops_field (f : V n → E) : Loops p f ↔ Echo p f :=
  ⟨fun h => congrFun h, fun h => funext h⟩

omit [Dilate E] in
theorem Loops.echo {f : V n → E} (h : Loops p f) : Echo p f := (loops_field _).1 h

theorem IsCSS.loops (h : IsCSS x) (p : ℕ) : Loops p x :=
  h (2 ^ (p : ℤ)) (by positivity)

namespace Loops

theorem eq (hx : Loops p x) : scroll p x = x := hx

theorem scroll_mul (hx : Loops p x) (k : ℤ) : scroll (k * p) x = x :=
  scroll_mul_of_fixed hx k

theorem of_dvd (hx : Loops p x) {q : ℕ} (hp : p ∣ q) : Loops q x := by
  obtain ⟨k, rfl⟩ := hp
  rw [Nat.mul_comm, Loops, Nat.cast_mul]
  exact hx.scroll_mul k

protected theorem dilate (hx : Loops p x) (a : ℝ) : Loops p (dilate a x) := by
  change scroll p (dilate a x) = _
  calc
    _ = dilate a (scroll p x) := dilate_comm ..
    _ = _ := by rw [hx.eq]

protected theorem scroll (hx : Loops p x) (j : ℤ) : Loops p (scroll j x) := hx.dilate _

protected theorem zero : Loops p (0 : E) := map_zero _
protected theorem neg (hx : Loops p x) : Loops p (-x) := by rw [Loops, map_neg, hx.eq]
protected theorem add (hx : Loops p x) (hy : Loops p y) : Loops p (x + y) := by
  rw [Loops, map_add, hx.eq, hy.eq]
protected theorem sub (hx : Loops p x) (hy : Loops p y) : Loops p (x - y) := by
  rw [Loops, map_sub, hx.eq, hy.eq]
protected theorem smul (hx : Loops p x) (a : ℝ) : Loops p (a • x) := by
  rw [Loops, map_smul, hx.eq]

theorem prod {y : F} (hx : Loops p x) (hy : Loops p y) : Loops p (x, y) :=
  Prod.ext hx hy

theorem fst {z : E × F} (h : Loops p z) : Loops p z.1 := congrArg Prod.fst h
theorem snd {z : E × F} (h : Loops p z) : Loops p z.2 := congrArg Prod.snd h

end Loops

namespace IsCSS

protected theorem zero : IsCSS (0 : E) := fun _ _ => map_zero _

protected theorem neg (hx : IsCSS x) : IsCSS (-x) :=
  fun a ha => by rw [map_neg, hx a ha]

protected theorem add (hx : IsCSS x) (hy : IsCSS y) : IsCSS (x + y) :=
  fun a ha => by rw [map_add, hx a ha, hy a ha]

protected theorem sub (hx : IsCSS x) (hy : IsCSS y) : IsCSS (x - y) :=
  fun a ha => by rw [map_sub, hx a ha, hy a ha]

protected theorem smul (hx : IsCSS x) (c : ℝ) : IsCSS (c • x) :=
  fun a ha => by rw [map_smul, hx a ha]

theorem prod {y : F} (hx : IsCSS x) (hy : IsCSS y) : IsCSS (x, y) :=
  fun a ha => Prod.ext (hx a ha) (hy a ha)

theorem fst {z : E × F} (h : IsCSS z) : IsCSS z.1 := fun a ha => congrArg Prod.fst (h a ha)
theorem snd {z : E × F} (h : IsCSS z) : IsCSS z.2 := fun a ha => congrArg Prod.snd (h a ha)

end IsCSS

/-! ## Twists -/

def LoopTwist (p : ℕ) (z : Circle) (x : Fin 2 → E) : Prop :=
  Twisted (scroll p) z x

omit [Dilate E] in
theorem loopTwist_field (z : Circle) (f : Fin 2 → V n → E) :
    LoopTwist p z f ↔ Twists p z f := .rfl

namespace LoopTwist

variable {u v : Fin 2 → E} {z : Circle}

theorem eq (hu : LoopTwist p z u) (i) : scroll p (u i) = cscale z u i := hu i

theorem map (hu : LoopTwist p z u) (L : E →ₗ[ℝ] F)
    (hL : ∀ i, L (scroll p (u i)) = scroll p (L (u i))) :
    LoopTwist p z (fun i => L (u i)) := by
  intro i
  rw [← hL, hu.eq]
  simp only [cscale_apply, map_sum, map_smul]

theorem fst {w : Fin 2 → E × F} (h : LoopTwist p z w) : LoopTwist p z (fun i => (w i).1) :=
  h.map (LinearMap.fst ..) (fun _ => rfl)

theorem snd {w : Fin 2 → E × F} (h : LoopTwist p z w) : LoopTwist p z (fun i => (w i).2) :=
  h.map (LinearMap.snd ..) (fun _ => rfl)

theorem prod {v : Fin 2 → F} (hu : LoopTwist p z u) (hv : LoopTwist p z v) :
    LoopTwist p z (fun i => (u i, v i)) := by
  intro i
  apply Prod.ext
  · rw [scroll_fst, hu.eq]; simp only [cscale_apply, Prod.fst_sum, Prod.smul_fst]
  · rw [scroll_snd, hv.eq]; simp only [cscale_apply, Prod.snd_sum, Prod.smul_snd]

protected theorem zero : LoopTwist p z (0 : Fin 2 → E) := by intro i; rw [map_zero]; exact map_zero _

protected theorem neg (hu : LoopTwist p z u) : LoopTwist p z (-u) := by
  intro i; rw [map_neg, Pi.neg_apply, map_neg, hu.eq]; rfl
protected theorem add (hu : LoopTwist p z u) (hv : LoopTwist p z v) : LoopTwist p z (u + v) := by
  intro i; rw [map_add, Pi.add_apply, map_add, hu.eq, hv.eq]; rfl
protected theorem sub (hu : LoopTwist p z u) (hv : LoopTwist p z v) : LoopTwist p z (u - v) := by
  intro i; rw [map_sub, Pi.sub_apply, map_sub, hu.eq, hv.eq]; rfl
protected theorem smul (hu : LoopTwist p z u) (a : ℝ) : LoopTwist p z (a • u) := by
  intro i; rw [map_smul, Pi.smul_apply, map_smul, hu.eq]; rfl

protected theorem dilate (hu : LoopTwist p z u) (a : ℝ) :
    LoopTwist p z (fun i => dilate a (u i)) :=
  hu.map (dilate a) fun _ => dilate_comm ..

protected theorem scroll (hu : LoopTwist p z u) (j : ℤ) :
    LoopTwist p z (fun i => scroll j (u i)) :=
  hu.dilate _

end LoopTwist
end

/-! ## The open equation region -/

def region (α : ℝ) : Set (V 4) := {x ∈ X | lat x < α}

/-- Supported in cap (on the cylinder). -/
def Cap {E : Type*} [Zero E] (α : ℝ) (f : V 4 → E) : Prop := ∀ x ∈ region α, f x = 0

variable {α β : ℝ} {x : V 4}

theorem mem_region : x ∈ region α ↔ x ≠ 0 ∧ lat x < α := Iff.rfl

theorem ne_zero_of_mem_region (hx : x ∈ region α) : x ≠ 0 := hx.1

theorem isOpen_region : IsOpen (region α) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have c := (contDiffAt_lat (k := 0) (ne_zero_of_mem_region hx)).continuousAt
  exact Filter.inter_mem (isOpen_X.mem_nhds hx.1) (c (gt_mem_nhds hx.2))

theorem region_mono (h : α ≤ β) : region α ⊆ region β :=
  fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

theorem smul_mem_region {a : ℝ} (ha : 0 < a) : a • x ∈ region α ↔ x ∈ region α := by
  simp [mem_region, lat_smul ha, ha.ne']

@[simp] theorem dy_mem_region (j : ℤ) : dy j x ∈ region α ↔ x ∈ region α :=
  smul_mem_region (by positivity)

namespace Cap

open Filter Topology

variable {E : Type*} {f g : V 4 → E}

section
variable [Zero E]

theorem mono (hf : Cap α f) (h : β ≤ α) : Cap β f := fun x hx => hf x (region_mono h hx)

theorem eqOn (hf : Cap α f) : EqOn f 0 (region α) := fun _ hx => hf _ hx

theorem eventuallyEq (hf : Cap α f) (hx : x ∈ region α) : f =ᶠ[𝓝 x] 0 :=
  hf.eqOn.eventuallyEq_of_mem (isOpen_region.mem_nhds hx)

protected theorem zero : Cap α (0 : V 4 → E) := fun _ _ => rfl
end

variable [AddCommGroup E]

protected theorem neg (hf : Cap α f) : Cap α (-f) :=
  fun x hx => by rw [Pi.neg_apply, hf x hx, neg_zero]

protected theorem add (hf : Cap α f) (hg : Cap α g) : Cap α (f + g) :=
  fun x hx => by rw [Pi.add_apply, hf x hx, hg x hx, add_zero]

protected theorem sub (hf : Cap α f) (hg : Cap α g) : Cap α (f - g) :=
  fun x hx => by rw [Pi.sub_apply, hf x hx, hg x hx, sub_zero]

variable [Module ℝ E]

protected theorem smul (hf : Cap α f) (a : ℝ) : Cap α (a • f) :=
  fun x hx => by rw [Pi.smul_apply, hf x hx, smul_zero]

protected theorem dilate (hf : Cap α f) {a : ℝ} (ha : 0 < a) : Cap α (dilate a f) :=
  fun _ hx => hf _ ((smul_mem_region ha).2 hx)

protected theorem scroll (hf : Cap α f) (j : ℤ) : Cap α (scroll j f) :=
  hf.dilate (by positivity)

end Cap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

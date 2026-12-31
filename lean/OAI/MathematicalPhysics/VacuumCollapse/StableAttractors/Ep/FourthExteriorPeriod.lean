module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Periodic fields for exterior continuation

We work with data, forces and solutions on the spacetime torus (on the cover).
`PerX` is the exact periodicity convention. `foldX` replaces the spatial variable
by the representative in the half-open cell.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Extensions

open Torus _root_.Filter
open scoped Real Topology

variable {E F G : Type}

/-- Periodic in the space directions with period `2π`, and in time with period `T`. -/
structure PerX (T : ℝ) (f : X 4 → E) : Prop where
  space (x : X 4) (k : Z 3) : f (x + X.cons 0 (step k)) = f x
  time : Cyl.Periodic f T

variable {T : ℝ} {x : X 4} {f : X 4 → E}

namespace PerX

lemma const (T : ℝ) (c : E) : PerX T (fun _ => c) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

lemma zero [Zero E] (T : ℝ) : PerX T (0 : X 4 → E) := const T 0

lemma map (hf : PerX T f) (p : E → F) : PerX T (fun x => p (f x)) :=
  ⟨fun x k => congrArg p (hf.space x k), fun x => congrArg p (hf.time x)⟩

lemma map₂ (hf : PerX T f) {g : X 4 → F} (hg : PerX T g)
    (p : E → F → G) : PerX T (fun x => p (f x) (g x)) :=
  ⟨fun x k => congrArg₂ p (hf.space x k) (hg.space x k),
    fun x => congrArg₂ p (hf.time x) (hg.time x)⟩

lemma add [Add E] {g : X 4 → E} (hf : PerX T f) (hg : PerX T g) : PerX T (f + g) :=
  map₂ hf hg (· + ·)

lemma sub [Sub E] {g : X 4 → E} (hf : PerX T f) (hg : PerX T g) : PerX T (f - g) :=
  map₂ hf hg (· - ·)

lemma neg [Neg E] (hf : PerX T f) : PerX T (-f) := map hf (-·)

lemma smul [SMul E F] {g : X 4 → F} (hf : PerX T f) (hg : PerX T g) :
    PerX T (fun x => f x • g x) := map₂ hf hg (· • ·)

lemma const_smul [SMul F E] (hf : PerX T f) (c : F) : PerX T (c • f) :=
  map hf (c • ·)

lemma int_mul (hf : PerX T f) (n : ℤ) : PerX (n*T) f := by
  refine ⟨hf.space, ?_⟩
  have e := X.cons_smul n T (0 : X 3)
  rw [smul_zero, Int.cast_smul_eq_zsmul] at e
  rw [Cyl.Periodic, e]
  exact Function.Periodic.zsmul hf.time n

lemma nat_mul (hf : PerX T f) (n : ℕ) : PerX (n*T) f := by
  simpa only [Int.cast_natCast] using hf.int_mul n

lemma slice (hf : PerX T f) (t : ℝ) : Per (fun x => f (X.cons t x)) := by
  intro x k
  have e := X.cons_add t 0 x (step k)
  rw [add_zero] at e
  dsimp only
  rw [e, hf.space]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pd (hf : PerX T f) (i : Fin 4) : PerX T (pd i f) :=
  ⟨fun x k => Function.Periodic.pd (fun y => hf.space y k) i x,
    Function.Periodic.pd hf.time i⟩

lemma pds (hf : PerX T f) (w : List (Fin 4)) : PerX T (pds w f) := by
  induction w with
  | nil => exact hf
  | cons i _ ih => exact ih.pd i

end PerX

/-- Fold the spatial variable into the half-open cell (`Torus.Fold.space`, here opaque). -/
def foldX (x : X 4) : X 4 :=
  Fold.space x

lemma foldX_mem (x : X 4) : X.tail (foldX x) ∈ cube 3 :=
  Fold.space_mem x

lemma foldX_norm (x : X 4) : ‖X.tail (foldX x)‖ ≤ π :=
  norm_le_of_mem_cube (foldX_mem x)

lemma foldX_time (x : X 4) : (foldX x) 0 = x 0 :=
  Fold.space_head x

lemma foldX_repr (x : X 4) : ∃ k : Z 3, foldX x = x + X.cons 0 (step k) :=
  ⟨_, rfl⟩

lemma foldX_eq {k : Z 3} (hx : X.tail (x + X.cons 0 (step k)) ∈ cube 3) :
    foldX x = x + X.cons 0 (step k) :=
  Fold.space_eq_of_mem hx

lemma foldX_of_lt (hx : ‖X.tail x‖ < π) : foldX x = x :=
  Fold.space_of_mem (mem_cube_of_lt hx)

lemma foldX_space (x : X 4) (k : Z 3) :
    foldX (x + X.cons 0 (step k)) = foldX x :=
  Fold.space_step x k

lemma foldX_add_time (x : X 4) (t : ℝ) :
    foldX (x + X.cons t 0) = foldX x + X.cons t 0 :=
  Fold.space_add_time x t

lemma perX_fold (hf : Cyl.Periodic f T) : PerX T (f ∘ foldX) :=
  ⟨fun x k => congrArg f (foldX_space x k),
    fun x => (congrArg f (foldX_add_time x T)).trans (hf _)⟩

lemma PerX.fold (hf : PerX T f) (x : X 4) : f (foldX x) = f x := hf.space _ _

lemma foldX_near (hx : ‖X.tail (foldX x)‖ < π) :
    foldX =ᶠ[𝓝 x] fun y => y + (foldX x - x) := by
  rcases foldX_repr x with ⟨k, e⟩
  rw [e] at hx
  rw [e, add_sub_cancel_left]
  filter_upwards [
    (continuous_id.add continuous_const).xtail.norm.continuousAt.eventually
      (gt_mem_nhds hx)] with y hy
  exact foldX_eq (mem_cube_of_lt hy)

/-- On a slightly enlarged cell, constancy in the collar makes folding
harmless, even at spatial edges. -/
lemma comp_foldX_eq {c : E}
    (hf : ∀ y, ‖X.tail y‖ ∈ Set.Icc (π - 0.1) (π + 0.1) → f y = c)
    (hx : ‖X.tail x‖ ≤ π + 0.1) : f (foldX x) = f x :=
  Fold.comp_space_eq (by norm_num) hf hx

lemma comp_foldX_near {c : E}
    (hf : ∀ y, ‖X.tail y‖ ∈ Set.Icc (π - 0.1) (π + 0.1) → f y = c) (x : X 4) :
    f ∘ foldX =ᶠ[𝓝 x] fun y => f (y + (foldX x - x)) := by
  have e : foldX x - x = X.cons 0 (step (Fold.wind (X.tail x))) := add_sub_cancel_left ..
  rw [e]
  exact Fold.comp_space_near (by norm_num) hf x

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pds_translate (w : List (Fin 4)) (v : X 4) :
    pds w (fun y => f (y + v)) = fun y => pds w f (y + v) :=
  pds_comp_add_right w f v

variable {c : E} (hf : ∀ y, ‖X.tail y‖ ∈ Set.Icc (π - 0.1) (π + 0.1) → f y = c)
include hf

lemma pds_comp_foldX (w : List (Fin 4)) (x : X 4) :
    pds w (f ∘ foldX) x = pds w f (foldX x) := by
  rw [pds_congr w (comp_foldX_near hf x), pds_translate]
  simp only [add_sub_cancel]

lemma cat_comp_foldX {k : ℕ∞} (h : CAt k f (foldX x)) :
    CAt k (f ∘ foldX) x := by
  let g := fun y => y + (foldX x - x)
  have ha : CAt k f (g x) := by simpa only [g, add_sub_cancel] using h
  have hg : CAt k g x := contDiffAt_id.add contDiffAt_const
  exact (ha.comp x hg).congr_of_eventuallyEq (comp_foldX_near hf x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

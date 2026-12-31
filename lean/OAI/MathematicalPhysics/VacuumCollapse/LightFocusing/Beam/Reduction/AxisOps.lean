module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Axis
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex matrix conventions

We use real probes on complex arrays, rather than complexifying
the geometric notation. See also `Stat.Rf.F` for a similar
convention with an arbitrary choice of basis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axis F]

abbrev CV := Idx E → ℂ
abbrev MatC := Matrix (Idx F) (Idx E) ℂ

variable {E F}
local notation "ii" => Complex.I

def enc : E →L[ℝ] CV E :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp coords.toContinuousLinearMap)

/-- Probe a complex vector as Re(c v) at all angles. -/
def probe (c : ℂ) : CV E →L[ℝ] E :=
  coords.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      Complex.reCLM.comp (c • ContinuousLinearMap.proj i))

lemma enc_apply (x : E) (i) : enc x i = coords x i := rfl

lemma probe_apply (c) (v : CV E) :
    coords (probe c v) = fun i => (c * v i).re := coords.apply_symm_apply _

lemma probe_enc (c : ℂ) (x : E) : probe c (enc x) = c.re • x := by
  apply coords.injective; funext i
  simp [probe_apply, enc_apply]

lemma probe_one_enc (x : E) : probe 1 (enc x) = x := by simp [probe_enc]

lemma enc_injective : Function.Injective (enc (E := E)) :=
  Function.LeftInverse.injective probe_one_enc

lemma enc_star (x : E) : star (enc x) = enc x :=
  funext fun _ => Complex.conj_ofReal _

lemma probe_span (v : CV E) :
    enc (probe 1 v) - ii • enc (probe ii v) = v := by
  funext i
  simp [enc_apply, probe_apply, mul_comm ii]

lemma probe_ext {v w : CV E} (h : ∀ c, probe c v = probe c w) : v = w :=
  (probe_span v).symm.trans (by rw [h, h, probe_span])

lemma probe_star_fixed {v : CV E} (h : star v = v) : enc (probe 1 v) = v := by
  funext i
  simp only [enc_apply, probe_apply, one_mul]
  exact Complex.conj_eq_iff_re.mp (congrFun h i)

lemma probe_csmul (c d : ℂ) (v : CV E) : probe c (d • v) = probe (c*d) v :=
  coords.injective (by simp only [probe_apply, Pi.smul_apply, smul_eq_mul, mul_assoc])

lemma probe_neg (c : ℂ) (v : CV E) : probe (-c) v = -probe c v :=
  coords.injective (by funext i; simp [probe_apply])

open Classical in
def unitV (i : Idx E) : E := coords.symm (Pi.single i 1)

lemma coords_unitV [DecidableEq (Idx E)] (i : Idx E) :
    coords (unitV i) = Pi.single i 1 := by
  funext j
  simp [unitV, Pi.single_apply]

lemma enc_unitV [DecidableEq (Idx E)] (i : Idx E) : enc (unitV i) = Pi.single i 1 := by
  funext j
  simp [enc_apply, coords_unitV, Pi.single_apply]
  split <;> simp

lemma unitV_expand (x : E) : ∑ i, coords x i • unitV i = x := by
  classical
  apply coords.injective; rw [map_sum]; funext i
  simp [coords_unitV, Finset.sum_apply, Pi.single_apply]

variable {ι : Type}

lemma enc_ext {A B : Matrix ι (Idx E) ℂ} (h : ∀ x, A *ᵥ enc x = B *ᵥ enc x) :
    A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun i => enc_unitV i ▸ h (unitV i)

lemma probe_mat_ext {A B : MatC E F}
    (h : ∀ v c, probe c (A *ᵥ v) = probe c (B *ᵥ v)) : A = B :=
  enc_ext fun _ => probe_ext (h _)

/-- Record complex values on real fibers as a matrix. -/
def cols (f : E → ι → ℂ) : Matrix ι (Idx E) ℂ :=
  .of fun i j => f (unitV j) i

lemma cols_enc {f : E → ι → ℂ} (h : IsLinearMap ℝ f) (x : E) :
    cols f *ᵥ enc x = f x := by
  have e : f x = ∑ j, coords x j • f (unitV j) := by
    calc
      _ = h.mk' _ (∑ j, coords x j • unitV j) := by rw [unitV_expand]; rfl
      _ = _ := by rw [map_sum]; simp_rw [map_smul]; rfl
  funext i
  rw [e, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ =>
    (mul_comm _ _).trans (Complex.real_smul ..).symm

/-- Real matrix of a function on real fibers (use with linear functions). -/
def mtxR (f : E → F) : Matrix (Idx F) (Idx E) ℝ :=
  .of fun i j => coords (f (unitV j)) i

def mtx (f : E → F) : MatC E F := (mtxR f).map Complex.ofReal

lemma mtx_enc {f : E → F} (h : IsLinearMap ℝ f) (x : E) :
    mtx f *ᵥ enc x = enc (f x) :=
  cols_enc (enc.toLinearMap.comp (h.mk' f)).isLinear _

lemma mtx_coords {f : E → F} (h : IsLinearMap ℝ f) (x : E) :
    mtxR f *ᵥ coords x = coords (f x) := by
  funext i
  apply Complex.ofReal_injective
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  exact congrFun (mtx_enc h x) i

lemma probe_mtx {f : E → F} (h : IsLinearMap ℝ f) (c : ℂ) (v : CV E) :
    probe c (mtx f *ᵥ v) = f (probe c v) := by
  rw [← probe_span v, Matrix.mulVec_sub, Matrix.mulVec_smul,
      mtx_enc h, mtx_enc h, map_sub, map_sub,
      probe_csmul, probe_csmul, probe_enc, probe_enc, probe_enc, probe_enc]
  exact Eq.symm (show h.mk' f _ = _ by rw [map_sub, map_smul, map_smul]; rfl)

lemma mtx_real (f : E → F) : (mtx f).map (starRingEnd ℂ) = mtx f :=
  Matrix.ext fun _ _ => Complex.conj_ofReal _

lemma mtx_mul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]
    {g : F → G} (h : IsLinearMap ℝ g) (f : E → F) :
    mtx g * mtx f = mtx (fun x => g (f x)) :=
  Matrix.ext fun _ _ => congrFun (mtx_enc h _) _

lemma mtxR_mul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis G]
    {g : F → G} (h : IsLinearMap ℝ g) (f : E → F) :
    mtxR g * mtxR f = mtxR (fun x => g (f x)) :=
  Matrix.ext fun _ _ => congrFun (mtx_coords h _) _

lemma mtxR_id [DecidableEq (Idx E)] :
    mtxR (fun x : E => x) = 1 :=
  Matrix.ext fun i j => by
    simp [mtxR, coords_unitV, Pi.single_apply, Matrix.one_apply]

lemma mtx_id [DecidableEq (Idx E)] :
    mtx (fun x : E => x) = 1 :=
  enc_ext fun _ => by rw [Matrix.one_mulVec]; exact mtx_enc LinearMap.id.isLinear _

lemma mtx_add (f g : E → F) :
    mtx (fun x => f x + g x) = mtx f + mtx g :=
  Matrix.ext fun _ _ => congrFun (map_add enc _ _) _

lemma mtx_smul (r : ℝ) (f : E → F) :
    mtx (fun x => r • f x) = r • mtx f :=
  Matrix.ext fun _ _ => congrFun (map_smul enc _ _) _

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X} {m : ℕ∞ω}

lemma cd_cols [Fintype ι] {f : X → E → ι → ℂ}
    (df : ∀ x, ContDiffAt ℝ m (fun t => f t x) z) :
    ContDiffAt ℝ m (fun t => cols (f t)) z :=
  contDiffAt_pi (Φ := fun t i j => f t (unitV j) i) |>.mpr fun _ =>
    contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp (df _) _

lemma cd_mtxR {f : X → E → F}
    (df : ∀ x, ContDiffAt ℝ m (fun t => f t x) z) :
    ContDiffAt ℝ m (fun t => mtxR (f t)) z :=
  contDiffAt_pi (Φ := fun t i j => coords (f t (unitV j)) i) |>.mpr fun _ =>
    contDiffAt_pi.mpr fun _ => contDiffAt_pi.mp
      ((df _).continuousLinearMap_comp coords.toContinuousLinearMap) _

lemma cd_mtx {f : X → E → F}
    (df : ∀ x, ContDiffAt ℝ m (fun t => f t x) z) :
    ContDiffAt ℝ m (fun t => mtx (f t)) z :=
  cd_cols (f := fun t x => enc (f t x)) fun _ =>
    (df _).continuousLinearMap_comp enc

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

module

public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.Fourier.RectangularTorus.Definition
public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.Analysis.AsymptoticField.ValuationHistory.HistorySpaces
import OAI.Analysis.VectorCalculus.DifferentialOperators


open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

/-! ## Normed velocity spaces -/

section

/-- Weight system: regularity exponent, radius and charged jet orders. -/
structure SolRate where
  σ : ℝ
  r : ℝ
  k : ℕ → ℕ

def SolRate.bc (m : ℕ) : SolRate := ⟨1, 1, fun _ => m⟩

def SolRate.gev (r : ℝ) : SolRate := ⟨2, r, id⟩

structure SolOK (p : SolRate) (L : ℝ) (f : R3 → R3) : Prop where
  per : IsPer L f
  bc : ∀ m, BoundedContDiff m f
  div : ∀ x, coordDivergence f x = 0
  bound : ∃ A, ∀ n, JetBoundOn (p.k n) p.σ p.r f univ A

variable {p : SolRate} {L : ℝ}

namespace SolOK
variable {f g : R3 → R3}

lemma smooth (hf : SolOK p L f) : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun m => (hf.bc m).contDiff

lemma zero : SolOK p L 0 :=
  ⟨.zero, fun _ => .const _, congrFun coordDivergence_op.zero, ⟨0, fun _ _ _ => .zero⟩⟩

lemma add (hf : SolOK p L f) (hg : SolOK p L g) : SolOK p L (f + g) := by
  obtain ⟨A, hA⟩ := hf.bound
  obtain ⟨B, hB⟩ := hg.bound
  refine ⟨hf.per.add hg.per, fun _ => (hf.bc _).add (hg.bc _), fun x => ?_,
    ⟨_, fun n => (hA n).add (hB n)⟩⟩
  rw [coordDivergence_op.add_pi (hf.smooth.differentiable (by simp) x)
    (hg.smooth.differentiable (by simp) x), hf.div, hg.div, add_zero]

lemma smul (hf : SolOK p L f) (c : ℝ) : SolOK p L (c • f) := by
  obtain ⟨A, hA⟩ := hf.bound
  exact ⟨(IsPer.const c).smul hf.per, fun _ => (hf.bc _).const_smul c,
    fun x => by rw [coordDivergence_op.const_smul_pi, Pi.smul_apply, hf.div, smul_zero],
    ⟨_, fun n => (hA n).const_smul c⟩⟩

-- Explicit noncomputable avoids compiler panic (Lean 4.32).
noncomputable def space (p : SolRate) (L : ℝ) : Submodule ℝ (R3 → R3) where
  carrier := SolOK p L
  zero_mem' := zero
  add_mem' := add
  smul_mem' c _ h := smul h c

end SolOK

/-- Periodic smooth solenoidal velocities with specified jet norm. -/
def SolX (p : SolRate) (L : ℝ) : Type := SolOK.space p L

abbrev Sol (m : ℕ) := SolX (.bc m)
abbrev SolG (r : ℝ) := SolX (.gev r)

namespace SolX

instance : FunLike (SolX p L) R3 R3 := ⟨Subtype.val, Subtype.val_injective⟩

@[ext] lemma ext {f g : SolX p L} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

def mk (f : R3 → R3) (hf : SolOK p L f) : SolX p L := ⟨f, hf⟩

@[simp] lemma coe_mk (f) (hf : SolOK p L f) : ⇑(mk f hf) = f := rfl

lemma ok (f : SolX p L) : SolOK p L f := f.2
lemma per (f : SolX p L) : IsPer L f := f.ok.per
lemma bc (f : SolX p L) : ∀ m, BoundedContDiff m (⇑f) := f.ok.bc
lemma div (f : SolX p L) : ∀ x, coordDivergence f x = 0 := f.ok.div
lemma smooth (f : SolX p L) : ContDiff ℝ ∞ (⇑f) := f.ok.smooth

instance : AddCommGroup (SolX p L) := inferInstanceAs (AddCommGroup (SolOK.space p L))
instance : Module ℝ (SolX p L) := inferInstanceAs (Module ℝ (SolOK.space p L))

@[simp] lemma zero_apply (x) : (0 : SolX p L) x = 0 := rfl
@[simp] lemma add_apply (f g : SolX p L) (x) : (f + g) x = f x + g x := rfl
@[simp] lemma neg_apply (f : SolX p L) (x) : (-f) x = -f x := rfl
@[simp] lemma sub_apply (f g : SolX p L) (x) : (f - g) x = f x - g x := rfl
@[simp] lemma smul_apply (c : ℝ) (f : SolX p L) (x) : (c • f) x = c • f x := rfl

instance : Norm (SolX p L) := ⟨fun f => ⨆ n, jetSupNorm (p.k n) p.σ p.r (⇑f) univ⟩

lemma bound (f : SolX p L) (n) : JetBoundOn (p.k n) p.σ p.r (⇑f) univ ‖f‖ := by
  obtain ⟨A, h⟩ := f.ok.bound
  apply (h n).sup.weaken
  refine le_ciSup (f := fun n => jetSupNorm (p.k n) _ _ _ _) ⟨A, ?_⟩ _
  rintro _ ⟨j, rfl⟩
  exact (h j).sup_le univ_nonempty

lemma norm_le {f : SolX p L} {A : ℝ}
    (h : ∀ n, JetBoundOn (p.k n) p.σ p.r (⇑f) univ A) : ‖f‖ ≤ A :=
  ciSup_le fun n => (h n).sup_le univ_nonempty

lemma norm_apply_le (f : SolX p L) (x) : ‖f x‖ ≤ ‖f‖ :=
  ((f.bound 0).everywhere x).norm_le

instance : NormedAddCommGroup (SolX p L) :=
  AddGroupNorm.toNormedAddCommGroup {
    toFun := norm
    map_zero' := le_antisymm
      (norm_le fun _ _ _ => .zero)
      ((norm_nonneg _).trans (norm_apply_le _ 0))
    add_le' f g := norm_le fun _ => (f.bound _).add (g.bound _)
    neg' f := by
      have h (g : SolX p L) : ‖-g‖ ≤ ‖g‖ := norm_le fun _ => (g.bound _).neg
      exact le_antisymm (h f) ((congrArg norm (neg_neg f)).ge.trans (h (-f)))
    eq_zero_of_map_eq_zero' f h := ext fun x =>
      norm_le_zero_iff.mp ((f.norm_apply_le x).trans h.le)
  }

instance : NormedSpace ℝ (SolX p L) where
  norm_smul_le c f := norm_le fun _ => (f.bound _).const_smul c

lemma dist_apply_le (f g : SolX p L) (x) : dist (f x) (g x) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (f - g).norm_apply_le x

def eval (x : R3) : SolX p L →L[ℝ] R3 :=
  ({ toFun := fun f => f x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : SolX p L →ₗ[ℝ] R3).mkContinuous
    1 (fun f => (f.norm_apply_le x).trans (one_mul _).ge)

@[simp] lemma eval_apply (x) (f : SolX p L) : eval x f = f x := rfl

@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → SolX p L) (x) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

variable {m : ℕ} {r : ℝ}

lemma jetOn (f : Sol m L) : JetBoundOn m 1 1 (⇑f) univ ‖f‖ := f.bound 0
lemma jetAt (f : Sol m L) (x) : JetBoundAt m 1 1 (⇑f) x ‖f‖ := f.jetOn.everywhere x

lemma norm_le_iff {f : Sol m L} {A : ℝ} :
    ‖f‖ ≤ A ↔ JetBoundOn m 1 1 (⇑f) univ A :=
  ⟨f.jetOn.weaken, fun h => norm_le fun _ => h⟩

lemma norm_eq (f : Sol m L) : ‖f‖ = bcNorm m (⇑f) :=
  le_antisymm (norm_le_iff.mpr (f.bc m).bound) (f.jetOn.sup_le univ_nonempty)

lemma gevOn (f : SolG r L) (k) : JetBoundOn k 2 r (⇑f) univ ‖f‖ := f.bound k
lemma gevAt (f : SolG r L) (k x) : JetBoundAt k 2 r (⇑f) x ‖f‖ := (f.gevOn k).everywhere x

lemma norm_gev_le_iff {f : SolG r L} {A : ℝ} :
    ‖f‖ ≤ A ↔ ∀ k, JetBoundOn k 2 r (⇑f) univ A :=
  ⟨fun h k => (f.gevOn k).weaken h, norm_le (f := f)⟩

def ofBC (m : ℕ) (f : R3 → R3) (hp : IsPer L f) (hb : ∀ n, BoundedContDiff n f)
    (hd : ∀ x, coordDivergence f x = 0) : Sol m L :=
  mk f ⟨hp, hb, hd, ⟨_, fun _ => (hb m).bound⟩⟩

@[simp] lemma coe_ofBC (m f) (hp : IsPer L f) (hb hd) : ⇑(ofBC m f hp hb hd) = f := rfl

def ofGev (f : R3 → R3) {A : ℝ} (hr : 0 < r)
    (hp : IsPer L f) (hb : ∀ k, JetBoundOn k 2 r f univ A)
    (hd : ∀ x, coordDivergence f x = 0) : SolG r L :=
  mk f ⟨hp, fun k => (hb k).bcOn hr, hd, ⟨A, hb⟩⟩

@[simp] lemma coe_ofGev (f) {A} (hr : 0 < r) (hp : IsPer L f) (hb hd) :
    ⇑(ofGev f (A := A) hr hp hb hd) = f := rfl

/-- Remember a smooth field at any finite level. -/
def toSol (f : SolX p L) (k : ℕ) : Sol k L :=
  ofBC k f f.per f.bc f.div

@[simp] lemma coe_toSol (f : SolX p L) (k) : ⇑(f.toSol k) = ⇑f := rfl

end SolX

end

/-!
## Strongly cadenced smooth velocities

`SmTime m L` has a norm only through level `m`, but requires càdlàg at
every finite level. Used in payloads of finite regularity.
-/

def SmTime.space (m : ℕ) (L : ℝ) : Submodule ℝ (Cad (Sol m L)) where
  carrier := {f | ∀ k, IsCad (fun t => (f t).toSol k)}
  zero_mem' k := IsCad.const (0 : Sol k L)
  add_mem' hf hg k := (hf k).add (hg k)
  smul_mem' c _ hf k := (hf k).map (continuous_const (y := c) |>.smul continuous_id)

/-- Càdlàg with limits at ±∞, at **every** finite spatial order. -/
def SmTime (m : ℕ) (L : ℝ) : Type := SmTime.space m L

namespace SmTime

variable {m : ℕ} {L : ℝ}

instance : NormedAddCommGroup (SmTime m L) :=
  inferInstanceAs (NormedAddCommGroup (SmTime.space m L))

instance : NormedSpace ℝ (SmTime m L) :=
  inferInstanceAs (NormedSpace ℝ (SmTime.space m L))

def toCad (f : SmTime m L) : Cad (Sol m L) := f.1

instance : FunLike (SmTime m L) ℝ (Sol m L) :=
  ⟨fun f => f.toCad, fun _ _ h => Subtype.ext (DFunLike.coe_injective h)⟩

@[ext] lemma ext {f g : SmTime m L} (h : ∀ t, f t = g t) : f = g := DFunLike.ext _ _ h

@[simp] lemma toCad_apply (f : SmTime m L) (t) : f.toCad t = f t := rfl
@[simp] lemma norm_toCad (f : SmTime m L) : ‖f.toCad‖ = ‖f‖ := rfl

def mk (f : ℝ → Sol m L) (hf : ∀ k, IsCad (fun t => (f t).toSol k)) : SmTime m L :=
  ⟨Cad.mk f (hf m), hf⟩

@[simp] lemma mk_apply (f : ℝ → Sol m L) (hf) (t) : mk f hf t = f t := rfl

lemma isCad (f : SmTime m L) : IsCad f := f.toCad.isCad
lemma isCad_all (f : SmTime m L) (k) : IsCad (fun t => (f t).toSol k) := f.2 k

@[simp] lemma zero_apply (t) : (0 : SmTime m L) t = 0 := rfl
@[simp] lemma add_apply (f g : SmTime m L) (t) : (f + g) t = f t + g t := rfl
@[simp] lemma neg_apply (f : SmTime m L) (t) : (-f) t = - f t := rfl
@[simp] lemma sub_apply (f g : SmTime m L) (t) : (f - g) t = f t - g t := rfl
@[simp] lemma smul_apply (c : ℝ) (f : SmTime m L) (t) : (c • f) t = c • f t := rfl

lemma norm_apply_le (f : SmTime m L) (t) : ‖f t‖ ≤ ‖f‖ := f.toCad.norm_apply_le t

lemma norm_le_iff {f : SmTime m L} {A : ℝ} : ‖f‖ ≤ A ↔ ∀ t, ‖f t‖ ≤ A :=
  Cad.norm_le_iff (f := f.toCad)

def const (u : Sol m L) : SmTime m L := mk (fun _ => u) fun _ => IsCad.const _

@[simp] lemma const_apply (u : Sol m L) (t) : const u t = u := rfl
@[simp] lemma norm_const (u : Sol m L) : ‖const u‖ = ‖u‖ := Cad.norm_const u

/-- Change the charged spatial order of a tape. -/
def order (f : SmTime m L) (k : ℕ) : SmTime k L :=
  mk (fun t => (f t).toSol _) fun j => f.isCad_all j

@[simp] lemma order_apply (f : SmTime m L) (k t) : f.order k t = (f t).toSol k := rfl

end SmTime

/-! ## Changing velocity space order; clipping -/
variable {L : ℝ} {k m : ℕ}

namespace SolX

lemma norm_toSol (f : Sol m L) (h : k ≤ m) : ‖f.toSol k‖ ≤ ‖f‖ :=
  norm_le_iff.mpr (f.jetOn.order h)

variable {r : ℝ}

/-- Fixed-order conversion cost. -/
def fee (k : ℕ) (r : ℝ) : ℝ := k.factorial * max 1 r⁻¹ ^ k

lemma fee_pos (k : ℕ) (r : ℝ) : 0 < fee k r := by unfold fee; positivity

private lemma weight (hr : 0 < r) {j : ℕ} (hj : j ≤ k) :
    jetWeight 1 1 j ≤ fee k r * jetWeight 2 r j := by
  have h : jetWeight 1 1 j =
      (j.factorial * (r⁻¹) ^ j : ℝ) * jetWeight 2 r j := by
    norm_num [jetWeight, max_eq_right hr.le]
    field_simp
  rw [h]
  refine mul_le_mul_of_nonneg_right ?_ (jetWeight_nonneg ..)
  unfold fee
  exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hj))
    ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)) (by positivity) (by positivity)

/-- Reduce to a finite jet bound of any order, risking a large loss. -/
lemma fee_jet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {k x A} (hr : 0 < r) (h : JetBoundAt k 2 r g x A) :
    JetBoundAt k 1 1 g x (SolX.fee k r * A) := by
  refine ⟨h.smooth, le_trans ?_ (mul_le_mul_of_nonneg_left h.le (SolX.fee_pos _ _).le)⟩
  unfold jetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact weight hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

lemma norm_toSol_gev (f : SolG r L) (hr : 0 < r) (k : ℕ) :
    ‖f.toSol k‖ ≤ fee k r * ‖f‖ :=
  norm_le_iff.mpr fun x _ => fee_jet hr (f.gevAt k x)

def castMap (hr : 0 < r) (k : ℕ) : SolG r L →L[ℝ] Sol k L :=
  ({ toFun := fun f => f.toSol _
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : SolG r L →ₗ[ℝ] Sol k L).mkContinuous
    (fee k r) (fun f => f.norm_toSol_gev hr k)

@[simp] lemma castMap_apply (hr : 0 < r) (k : ℕ) (f : SolG r L) :
    castMap hr k f = f.toSol k := rfl

end SolX

namespace SmTime

lemma norm_order (f : SmTime m L) (h : k ≤ m) : ‖f.order k‖ ≤ ‖f‖ :=
  norm_le_iff.mpr fun _ => (SolX.norm_toSol _ h).trans (f.norm_apply_le _)

variable {r : ℝ} (hr : 0 < r)

def ofGev (hr : 0 < r) (m : ℕ) (f : Cad (SolG r L)) : SmTime m L :=
  mk (fun t => (f t).toSol m) (fun k => f.isCad.map (SolX.castMap hr k).continuous)

@[simp] lemma ofGev_apply (m : ℕ) (f : Cad (SolG r L)) (t : ℝ) :
    ofGev hr m f t = (f t).toSol m := rfl

lemma norm_ofGev (m : ℕ) (f : Cad (SolG r L)) :
    ‖ofGev hr m f‖ ≤ SolX.fee m r * ‖f‖ :=
  norm_le_iff.mpr fun _ => (SolX.norm_toSol_gev _ hr m).trans
    (mul_le_mul_of_nonneg_left (f.norm_apply_le _) (SolX.fee_pos _ _).le)

def castMap (hr : 0 < r) (m : ℕ) : Cad (SolG r L) →L[ℝ] SmTime m L :=
  ({ toFun := ofGev hr m
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Cad (SolG r L) →ₗ[ℝ] SmTime m L).mkContinuous
    _ (norm_ofGev hr m)

@[simp] lemma castMap_apply (m : ℕ) (f : Cad (SolG r L)) :
    castMap hr m f = ofGev hr m f := rfl

/-- Cut to a left-closed, right-open time interval. -/
def clip (a b : ℝ) (f : SmTime m L) : SmTime m L :=
  mk (fun t => if t ∈ Ico a b then f t else 0) fun k => by
    convert (Cad.segment a b (f.order k).toCad).isCad using 1
    ext t
    rw [Cad.segment_apply]
    split <;> rfl

@[simp] lemma clip_apply (a b : ℝ) (f : SmTime m L) (t : ℝ) :
    clip a b f t = if t ∈ Ico a b then f t else 0 := rfl

lemma norm_clip (a b : ℝ) (f : SmTime m L) : ‖clip a b f‖ ≤ ‖f‖ := by
  refine norm_le_iff.mpr fun t => ?_
  rw [clip_apply]
  split
  · exact norm_apply_le ..
  simp

end SmTime

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes

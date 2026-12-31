module

public import OAI.MathematicalPhysics.NewtonianGravity.JacobiDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Logic.Equiv.Fintype

@[expose] public section

noncomputable section

/-!
## Single Jacobi modes

Key identities: reading and injecting a single mode are mass-adjoint for
*any* bilinear form in the spatial variables (`form_write_left`, etc.);
compatible modes are orthogonal (`Compat.read_write`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mode

open scoped FastNormed FastBox FastBoxCLM

variable {ι : Type} {d d' : ℕ}

open scoped RealInnerProductSpace

variable (a : Mode ι)

section

lemma flip_flip : a.flip.flip = a := rfl

lemma flip_pair (i j : ι) (h : i ≠ j) : (pair i j h).flip = pair j i h.symm := rfl

variable [DecidableEq ι]

lemma left_subset_support : a.left ⊆ a.support := Finset.subset_union_left

lemma right_subset_support : a.right ⊆ a.support := Finset.subset_union_right

lemma support_nonempty : a.support.Nonempty := a.left_nonempty.mono a.left_subset_support

lemma support_flip : a.flip.support = a.support := Finset.union_comm ..

variable {a} {b : Mode ι}

lemma Compat.symm (h : a.Compat b) : b.Compat a := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h.symm)

end

section

variable (m : Mass ι)

lemma disp_apply (q : Config ι d) :
    a.disp m q = m.center a.right q - m.center a.left q := rfl

lemma read_apply (q : Config ι d) :
    a.read m q = Real.sqrt (a.red m) • a.disp m q := rfl

lemma write_apply (x : V d) (i : ι) : a.write m x i = a.coeff m i • x := rfl

lemma readPair_apply (z : Phase ι d) :
    a.readPair m z = (a.read m z.1, a.read m z.2) := rfl

lemma writePair_apply (p : V d × V d) :
    a.writePair m p = (a.write m p.1, a.write m p.2) := rfl

lemma red_flip : a.flip.red m = a.red m := by
  unfold red flip
  rw [mul_comm, add_comm]

lemma read_flip : a.flip.read m (d := d) = -a.read m := by
  apply ContinuousLinearMap.ext; intro q
  rw [neg_apply, read_apply, read_apply, red_flip,
    disp_apply, disp_apply, ← smul_neg, neg_sub]
  rfl

lemma write_flip : a.flip.write m (d := d) = -a.write m := by
  apply ContinuousLinearMap.ext; intro x
  funext i
  simp only [neg_apply, Pi.neg_apply, write_apply, coeff,
    red_flip, ← neg_smul, ← mul_neg, neg_sub]
  rfl

lemma red_pair (i j : ι) (h : i ≠ j) :
    (pair i j h).red m = m i * m j / (m i + m j) := by simp [red, pair]

lemma coeff_left {i : ι} (hi : i ∈ a.left) :
    a.coeff m i = -Real.sqrt (a.red m) / m.weight a.left := by
  have h : i ∉ a.right := Finset.disjoint_left.mp a.disjoint hi
  simp [coeff, h, hi, div_eq_mul_inv]

lemma coeff_right {i : ι} (hi : i ∈ a.right) :
    a.coeff m i = Real.sqrt (a.red m) / m.weight a.right := by
  have h : i ∉ a.left := Finset.disjoint_right.mp a.disjoint hi
  simp [coeff, h, hi, div_eq_mul_inv]

lemma coeff_of_notMem [DecidableEq ι] {i : ι} (hi : i ∉ a.support) :
    a.coeff m i = 0 := by
  have hl : i ∉ a.left := fun hi' => hi (a.left_subset_support hi')
  have hr : i ∉ a.right := fun hi' => hi (a.right_subset_support hi')
  simp [coeff, hl, hr]

lemma read_map (R : V d →L[ℝ] V d') (q : Config ι d) :
    a.read m (fun i => R (q i)) = R (a.read m q) := by
  simp only [read_apply, disp_apply, Mass.center_apply, map_smul, map_sum, map_sub]

lemma write_map (R : V d →L[ℝ] V d') (x : V d) (i : ι) :
    a.write m (R x) i = R (a.write m x i) := by rw [write_apply, write_apply, map_smul]

lemma weight_smul_mass (b : ℝ) (s : Finset ι) :
    Mass.weight (b • m) s = b * m.weight s := by
  simp only [Mass.weight, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

lemma center_smul_mass {b : ℝ} (hb : b ≠ 0) (s : Finset ι) (q : Config ι d) :
    Mass.center (b • m) s q = m.center s q := by
  simp only [Mass.center_apply, weight_smul_mass, Pi.smul_apply, smul_eq_mul,
    mul_smul, ← Finset.smul_sum, mul_inv_rev, inv_smul_smul₀ hb]

lemma red_smul_mass (b : ℝ) : a.red (b • m) = b * a.red m := by
  rw [red, weight_smul_mass, weight_smul_mass, red, ← mul_add]
  vector

lemma read_smul_mass {b : ℝ} (hb : 0 < b) :
    a.read (b • m) (d := d) = Real.sqrt b • a.read m := by
  apply ContinuousLinearMap.ext; intro q
  simp only [smul_apply, read_apply, red_smul_mass, disp_apply,
    center_smul_mass m hb.ne', Real.sqrt_mul hb.le, mul_smul]

lemma write_smul_mass {b : ℝ} (hb : 0 < b) :
    a.write (b • m) (d := d) = (Real.sqrt b)⁻¹ • a.write m := by
  apply ContinuousLinearMap.ext; intro x; funext i
  simp only [smul_apply, Pi.smul_apply, write_apply, coeff,
    red_smul_mass, Real.sqrt_mul hb.le, weight_smul_mass, mul_inv_rev]
  split_ifs <;> vector [hb, Real.sq_sqrt hb.le]

variable [Fintype ι]

open Classical in
private lemma center_eq_sum (s : Finset ι) (q : Config ι d) :
    m.center s q =
      ∑ i, (if i ∈ s then (m.weight s)⁻¹ else 0) • m i • q i := by
  simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Mass.center_apply, Finset.smul_sum]

lemma read_eq_sum (q : Config ι d) :
    a.read m q = ∑ i, (m i * a.coeff m i) • q i := by
  rw [read_apply, disp_apply, center_eq_sum, center_eq_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold coeff
  vector

section
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma form_write_left (B : V d →L[ℝ] V d →L[ℝ] G) (x : V d) (q : Config ι d) :
    m.form B (a.write m x) q = B x (a.read m q) := by
  simp only [Mass.form_apply, write_apply, map_smul, smul_apply, read_eq_sum, map_sum,
    mul_smul]

lemma form_write_right (B : V d →L[ℝ] V d →L[ℝ] G) (q : Config ι d) (x : V d) :
    m.form B q (a.write m x) = B (a.read m q) x := by
  simp only [Mass.form_apply, write_apply, map_smul, smul_apply, read_eq_sum, map_sum,
    sum_apply, mul_smul]
end

lemma pairing_write_left (x : V d) (q : Config ι d) :
    m.pairing (a.write m x) q = ⟪x, a.read m q⟫ := a.form_write_left m (innerSL ℝ) x q

lemma pairing_write_right (q : Config ι d) (x : V d) :
    m.pairing q (a.write m x) = ⟪a.read m q, x⟫ := a.form_write_right m (innerSL ℝ) q x

lemma symp_writePair (p : V d × V d) (z : Phase ι d) :
    m.symp d (a.writePair m p) z = Symp.canon (V d) p (a.readPair m z) := by
  rw [Mass.symp_apply, writePair_apply]
  simp only [pairing_write_left, pairing_write_right, readPair_apply, Symp.canon_apply]

end

variable {m : Mass ι} (hm : m.Pos)
include hm

lemma red_pos : 0 < a.red m := by
  have hl := hm.weight_pos a.left_nonempty
  have hr := hm.weight_pos a.right_nonempty
  exact div_pos (mul_pos hl hr) (add_pos hl hr)

lemma read_pair (i j : ι) (h : i ≠ j) (q : Config ι d) :
    (pair i j h).read m q = Real.sqrt ((pair i j h).red m) • (q j - q i) := by
  rw [read_apply, disp_apply]
  simp only [pair, hm.center_singleton]

lemma read_const (x : V d) : a.read m (fun _ => x) = 0 := by
  rw [read_apply, disp_apply, hm.center_const a.left_nonempty, hm.center_const a.right_nonempty,
    sub_self, smul_zero]

lemma read_write (x : V d) : a.read m (a.write m x) = x := by
  have hl := hm.weight_pos a.left_nonempty
  have hr := hm.weight_pos a.right_nonempty
  have hs := Real.sq_sqrt (a.red_pos hm).le
  have h₁ : m.center a.left (a.write m x) =
      (-Real.sqrt (a.red m) / m.weight a.left) • x :=
    hm.center_eq_of_const a.left_nonempty fun i hi => by rw [write_apply, coeff_left _ _ hi]
  have h₂ : m.center a.right (a.write m x) =
      (Real.sqrt (a.red m) / m.weight a.right) • x :=
    hm.center_eq_of_const a.right_nonempty fun i hi => by rw [write_apply, coeff_right _ _ hi]
  rw [read_apply, disp_apply, h₁, h₂]
  unfold red at hs ⊢
  vector [hl, hr, add_pos hl hr, hs]

lemma readPair_writePair (p : V d × V d) : a.readPair m (a.writePair m p) = p := by
  simp only [readPair_apply, writePair_apply, read_write a hm]

variable [Fintype ι]

lemma cm_write (x : V d) : m.cm (a.write m x) = 0 := by
  have h := a.read_const hm x
  rw [read_eq_sum] at h
  simp only [Mass.cm, Mass.center_apply, write_apply, ← mul_smul]
  rw [h, smul_zero]

lemma com_writePair (p : V d × V d) : m.com (a.writePair m p) = 0 := by
  simp only [Mass.com_apply, writePair_apply, a.cm_write hm, smul_zero, Prod.mk_zero_zero]

lemma read_central (q : Config ι d) : a.read m (m.central q) = a.read m q := by
  have h : m.central q = q - (fun _ => m.cm q) := funext (m.central_apply q)
  rw [h, map_sub, a.read_const hm, sub_zero]

lemma readPair_centralPhase (z : Phase ι d) :
    a.readPair m (m.centralPhase z) = a.readPair m z := by
  simp only [readPair_apply, Mass.centralPhase_apply, a.read_central hm]

section
variable {a} {b : Mode ι} [DecidableEq ι]

omit [Fintype ι] in
variable (a) in
lemma read_of_const {q : Config ι d} {v : V d}
    (hq : ∀ i ∈ a.support, q i = v) :
    a.read m q = 0 := by
  rw [read_apply, disp_apply,
    hm.center_eq_of_const a.left_nonempty (fun i hi => hq i (a.left_subset_support hi)),
    hm.center_eq_of_const a.right_nonempty (fun i hi => hq i (a.right_subset_support hi)),
    sub_self, smul_zero]

omit [Fintype ι] in
lemma Below.read_write (h : a.Below b) (x : V d) :
    a.read m (b.write m x) = 0 := by
  rcases h with hl | hr
  · exact a.read_of_const hm
      (v := (-Real.sqrt (b.red m) / m.weight b.left) • x)
      fun i hi => by rw [write_apply, coeff_left _ _ (hl hi)]
  · exact a.read_of_const hm
      (v := (Real.sqrt (b.red m) / m.weight b.right) • x)
      fun i hi => by rw [write_apply, coeff_right _ _ (hr hi)]

lemma Compat.read_write (h : a.Compat b) (x : V d) :
    a.read m (b.write m x) = 0 := by
  rcases h with h | h | h
  · exact h.read_write hm x
  · apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [← pairing_write_left, pairing_write_right, h.read_write hm, inner_zero_left]
  · exact a.read_of_const hm (v := 0) fun i hi => by
      rw [write_apply, coeff_of_notMem _ _ (Finset.disjoint_left.mp h hi), zero_smul]

lemma Compat.readPair_writePair (h : a.Compat b) (p : V d × V d) :
    a.readPair m (b.writePair m p) = 0 := by
  simp only [readPair_apply, writePair_apply, h.read_write hm, Prod.mk_zero_zero]

end

end OAI.MathematicalPhysics.NewtonianGravity.Mode

/-!
## Full frame

A family of modes, pairwise compatible and in the right number, gives full
canonical coordinates on the centered problem. In laboratory phase space one
just adds the center pair.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox FastBoxCLM

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {ι κ : Type} {d : ℕ} [Fintype ι] [Fintype κ]

namespace Modes

/-- Total angular momentum of the modes. -/
def J (y : Modes κ d) : Biv d := ∑ k, wedge (y k).1 (y k).2

/-- Canonical form (product). -/
def symp (κ : Type) (d : ℕ) [Fintype κ] : Symp.Bil (Modes κ d) :=
  Symp.piForm (fun _ => Symp.canon (V d))

lemma symp_apply (y w : Modes κ d) :
    symp κ d y w = ∑ k, Symp.canon (V d) (y k) (w k) :=
  Symp.piForm_apply (fun _ => Symp.canon (V d)) _ _

end Modes

namespace Jacobi

/-- Uniform state with prescribed mass-normalized center pair. -/
def uniform (m : Mass ι) : (V d × V d) →L[ℝ] Phase ι d :=
  let F : V d →L[ℝ] Config ι d := pi (fun _ => (Real.sqrt m.total)⁻¹ • 1)
  prodMap F F

lemma uniform_apply (m : Mass ι) (c : V d × V d) :
    uniform m c = (fun _ => (Real.sqrt m.total)⁻¹ • c.1,
                    fun _ => (Real.sqrt m.total)⁻¹ • c.2) := rfl

variable [DecidableEq ι]
variable (j : Jacobi ι κ)

include j in
lemma nonempty : Nonempty ι := by
  exact Fintype.card_pos_iff.mp (j.card ▸ Nat.succ_pos _)

section
variable (m : Mass ι)

/-- Full state coordinates, including the center pair. -/
def encode : Phase ι d →L[ℝ] (V d × V d) × Modes κ d :=
  m.com.prod (j.read m)

/-- Return to laboratory frame. -/
def decode : (V d × V d) × Modes κ d →L[ℝ] Phase ι d :=
  (uniform m).comp (fst ℝ _ _) + (j.write m).comp (snd ℝ _ _)

lemma encode_apply (z : Phase ι d) :
    j.encode m z = (m.com z, j.read m z) := rfl

lemma decode_apply (x : (V d × V d) × Modes κ d) :
    j.decode m x = uniform m x.1 + j.write m x.2 := rfl

lemma read_apply (z : Phase ι d) (k : κ) :
    j.read m z k = (j.mode k).readPair m z := rfl

lemma write_apply (y : Modes κ d) :
    j.write m y = ∑ k, (j.mode k).writePair m (y k) := by
  rw [write, sum_apply]
  rfl

lemma write_single [DecidableEq κ] (k : κ) (p : V d × V d) :
    j.write m (Pi.single k p) = (j.mode k).writePair m p := by
  rw [write_apply, Finset.sum_eq_single k]
  · rw [Pi.single_eq_same]
  · intros; rw [Pi.single_eq_of_ne ‹_›, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma symp_write_left (y : Modes κ d) (z : Phase ι d) :
    m.symp d (j.write m y) z = Modes.symp κ d y (j.read m z) := by
  simp only [write_apply, map_sum, sum_apply, Mode.symp_writePair, Modes.symp_apply, read_apply]

lemma read_rotate (R : V d →L[ℝ] V d) (z : Phase ι d) (k : κ) :
    j.read m (rotatePhase R z) k = (R (j.read m z k).1, R (j.read m z k).2) := by
  have h : rotatePhase R z = (fun i => R (z.1 i), fun i => R (z.2 i)) := rfl
  simp only [h, read_apply, Mode.readPair_apply, Mode.read_map]

lemma read_similarity (a : ℝ) (z : Phase ι d) (k : κ) :
    j.read m (similarity a z) k = (a ^ 2 • (j.read m z k).1, a⁻¹ • (j.read m z k).2) := by
  have h : similarity a z = (a ^ 2 • z.1, a⁻¹ • z.2) := rfl
  simp only [h, read_apply, Mode.readPair_apply, map_smul]

end

variable {m : Mass ι} (hm : m.Pos)
include hm

lemma com_write (y : Modes κ d) : m.com (j.write m y) = 0 := by
  simp only [write_apply, map_sum, Mode.com_writePair _ hm, Finset.sum_const_zero]

lemma read_write (y : Modes κ d) : j.read m (j.write m y) = y := by
  funext k
  rw [read_apply, write_apply, map_sum, Finset.sum_eq_single k]
  · exact Mode.readPair_writePair _ hm _
  · exact fun l _ hl => (j.pairwise hl.symm).readPair_writePair hm _
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [DecidableEq ι] in
lemma com_uniform [Nonempty ι] (p : V d × V d) : m.com (uniform m p) = p := by
  simp only [Mass.com_apply, uniform_apply, hm.cm_const,
    smul_inv_smul₀ (Real.sqrt_pos_of_pos hm.total_pos).ne']

lemma read_uniform (p : V d × V d) : j.read m (uniform m p) = 0 := by
  funext k
  rw [read_apply, uniform_apply, Mode.readPair_apply, Mode.read_const _ hm, Mode.read_const _ hm]
  rfl

lemma encode_decode (x : (V d × V d) × Modes κ d) : j.encode m (j.decode m x) = x := by
  have := j.nonempty
  rw [encode_apply]
  simp only [decode_apply, map_add, com_uniform hm, com_write _ hm,
    add_zero, read_uniform _ hm, read_write _ hm, zero_add]

lemma injective_encode (d : ℕ) : Function.Injective (j.encode m (d := d)) := by
  have hd : Module.finrank ℝ (Phase ι d) = Module.finrank ℝ ((V d × V d) × Modes κ d) := by
    simp only [Phase, Config, Modes, Module.finrank_prod, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← j.card]
    ring
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := (j.encode m).toLinearMap)).mpr fun x => ⟨_, j.encode_decode hm x⟩

lemma decode_encode (z : Phase ι d) : j.decode m (j.encode m z) = z :=
  j.injective_encode hm d (j.encode_decode hm _)

/-- Full change of coordinates. -/
def coords (hm : m.Pos) : Phase ι d ≃L[ℝ] (V d × V d) × Modes κ d where
  toLinearMap := (j.encode m).toLinearMap
  invFun := j.decode m
  left_inv := j.decode_encode hm
  right_inv := j.encode_decode hm
  continuous_toFun := (j.encode m).continuous
  continuous_invFun := (j.decode m).continuous

lemma coords_apply (z : Phase ι d) : j.coords hm z = j.encode m z := rfl

lemma coords_symm_apply (x : (V d × V d) × Modes κ d) :
    (j.coords hm).symm x = j.decode m x := rfl

lemma write_read (z : Phase ι d) : j.write m (j.read m z) = m.centralPhase z := by
  have := j.nonempty
  apply j.injective_encode hm d
  rw [encode_apply, encode_apply, com_write _ hm, hm.com_centralPhase, read_write _ hm]
  congr 1
  funext k
  rw [read_apply, read_apply, Mode.readPair_centralPhase _ hm]

lemma write_read_of_com_zero {z : Phase ι d} (hz : m.com z = 0) :
    j.write m (j.read m z) = z := by
  have := j.nonempty
  rw [j.write_read hm, hm.centralPhase_of_com_zero hz]

lemma symp_write (y w : Modes κ d) :
    m.symp d (j.write m y) (j.write m w) = Modes.symp κ d y w := by
  rw [symp_write_left, j.read_write hm]

lemma form_eq' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : V d →L[ℝ] V d →L[ℝ] G) (z w : Phase ι d) :
    m.form B z.1 w.2 =
      B (m.com z).1 (m.com w).2 + ∑ k, B (j.read m z k).1 (j.read m w k).2 := by
  have := j.nonempty
  have hs := Real.sqrt_pos_of_pos hm.total_pos
  have hz := congrArg Prod.fst (j.decode_encode hm z)
  rw [decode_apply, encode_apply, Prod.fst_add] at hz
  conv_lhs => rw [← hz]
  rw [map_add, add_apply]
  congr 1
  · simp only [uniform_apply, Mass.com_apply, inv_smul_smul₀ hs.ne', hm.form_const_left,
      map_smul, smul_apply, smul_smul, Real.mul_self_sqrt hm.total_pos.le]
  · simp only [write_apply, Prod.fst_sum, map_sum, sum_apply, read_apply,
      Mode.writePair_apply, Mode.form_write_left, Mode.readPair_apply]

lemma pairing_eq (z w : Phase ι d) :
    m.pairing z.1 w.2 =
      ⟪(m.com z).1, (m.com w).2⟫ + ∑ k, ⟪(j.read m z k).1, (j.read m w k).2⟫ :=
  j.form_eq' hm (innerSL ℝ) z w

lemma preserves_encode (d : ℕ) :
    Symp.Preserves (m.symp d) (Symp.prodForm (Symp.canon (V d)) (Modes.symp κ d))
      (j.encode m) := by
  intro z w
  rw [Mass.symp_apply, j.pairing_eq hm, j.pairing_eq hm]
  simp only [encode_apply, Symp.prodForm_apply, Modes.symp_apply, Symp.canon_apply,
    Finset.sum_sub_distrib]
  exact sub_add_sub_comm ..

lemma preserves_decode (d : ℕ) :
    Symp.Preserves (Symp.prodForm (Symp.canon (V d)) (Modes.symp κ d)) (m.symp d)
      (j.decode m) := by
  intro x y
  rw [← j.preserves_encode hm d, j.encode_decode hm, j.encode_decode hm]

/-- Any spatial bilinear form summed with mass weights becomes an unweighted
sum on Jacobi pairs including the center. -/
lemma form_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : V d →L[ℝ] V d →L[ℝ] G) (z : Phase ι d) :
    m.form B z.1 z.2 =
      B (m.com z).1 (m.com z).2 + ∑ k, B (j.read m z k).1 (j.read m z k).2 := j.form_eq' hm B z z

lemma J_eq (z : Phase ι d) :
    m.J z = wedge (m.com z).1 (m.com z).2 + Modes.J (j.read m z) := j.form_eq hm wedge z

lemma inertia_eq (z : Phase ι d) :
    m.inertia z.1 = ‖(m.com z).1‖ ^ 2 + ∑ k, ‖(j.read m z k).1‖ ^ 2 := by
  have h := j.pairing_eq hm z (z.1, z.1)
  simpa only [Mass.inertia, Mass.com_apply, read_apply, Mode.readPair_apply,
    real_inner_self_eq_norm_sq] using h

lemma K_eq (z : Phase ι d) :
    m.K z.2 = (‖(m.com z).2‖ ^ 2 + ∑ k, ‖(j.read m z k).2‖ ^ 2) / 2 := by
  simp only [Mass.K, j.inertia_eq hm (z.2, z.2), Mass.com_apply, read_apply, Mode.readPair_apply]

lemma J_write (y : Modes κ d) : m.J (j.write m y) = Modes.J y := by
  rw [j.J_eq hm, j.com_write hm, j.read_write hm, Prod.snd_zero, map_zero, zero_add]

end Jacobi
end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Building a Jacobi frame

Any partial family of compatible modes can be completed. These lemmas are
useful to choose coordinates with a specified pair or cluster merger
first, etc., without committing to the rest of the merge tree.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mode

open Finset

variable {ι : Type} [DecidableEq ι] (b : Mode ι)

lemma left_ssubset : b.left ⊂ b.support := by
  obtain ⟨i, hi⟩ := b.right_nonempty
  exact ⟨b.left_subset_support, fun h =>
    disjoint_left.mp b.disjoint (h (b.right_subset_support hi)) hi⟩

lemma right_ssubset : b.right ⊂ b.support := by
  rw [← b.support_flip]
  exact b.flip.left_ssubset

lemma one_lt_card : 1 < b.support.card :=
  lt_of_le_of_lt (card_pos.mpr b.left_nonempty) (card_lt_card b.left_ssubset)

private lemma not_disjoint {s : Finset ι} (hs : b.support ⊆ s) :
    ¬Disjoint b.support s := by
  obtain ⟨i, hi⟩ := b.support_nonempty
  exact fun hd => disjoint_left.mp hd hi (hs hi)

lemma Below.ssubset {x y : Mode ι} (h : x.Below y) : x.support ⊂ y.support := by
  rcases h with h | h
  · exact Finset.ssubset_of_subset_of_ssubset h y.left_ssubset
  · exact Finset.ssubset_of_subset_of_ssubset h y.right_ssubset

lemma not_compat : ¬b.Compat b := by
  rintro (h | h | h)
  · exact h.ssubset.2 (Subset.refl _)
  · exact h.ssubset.2 (Subset.refl _)
  · exact b.not_disjoint (Subset.refl _) h

private lemma split {s t : Finset ι} (h : t ⊂ s) (hne : t.Nonempty) :
    ∃ b : Mode ι, b.support = s ∧ b.left = t ∧ b.right = s \ t :=
  ⟨⟨t, s \ t, hne, sdiff_nonempty.mpr h.2, disjoint_sdiff⟩,
    union_sdiff_of_subset h.1, rfl, rfl⟩

variable {α : Type} [Fintype α] {a : α → Mode ι}
variable (ha : Pairwise fun i j => (a i).Compat (a j))
include ha

/-- Choose the top merge on s. Take a prescribed mode of maximal support
(among those inside s); if its support is s this is the top merge itself,
otherwise use that support for one child. -/
private lemma root {s : Finset ι} (hs : 1 < s.card) :
    ∃ b : Mode ι, b.support = s ∧
      ∀ i, (a i).support ⊆ s → a i = b ∨ (a i).Below b := by
  let I := univ.filter fun i => (a i).support ⊆ s
  have hmem (i) : i ∈ I ↔ (a i).support ⊆ s := by simp [I]
  by_cases h : I.Nonempty
  · obtain ⟨k, hk, hm⟩ := exists_max_image I (fun i => (a i).support.card) h
    have hsub := (hmem _).mp hk
    have hcases (i) (hi : (a i).support ⊆ s) :
        a i = a k ∨ (a i).Below (a k) ∨ Disjoint (a i).support (a k).support := by
      by_cases e : i = k
      · exact .inl (congrArg _ e)
      right
      rcases ha e with hb | hb | hd
      · exact .inl hb
      · exact (not_lt_of_ge (hm i ((hmem i).mpr hi)) (card_lt_card hb.ssubset)).elim
      · exact .inr hd
    by_cases e : (a k).support = s
    · refine ⟨a k, e, fun i hi => ?_⟩
      rcases hcases i hi with he | hb | hd
      · exact .inl he
      · exact .inr hb
      · exact ((a i).not_disjoint hi (e ▸ hd)).elim
    · obtain ⟨b, hb, hl, hr⟩ :=
        split (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, e⟩) (a k).support_nonempty
      refine ⟨b, hb, fun i hi => .inr ?_⟩
      unfold Below
      rw [hl, hr]
      rcases hcases i hi with he | hb | hd
      · rw [he]; exact .inl (Subset.refl _)
      · exact .inl hb.ssubset.1
      · exact .inr (subset_sdiff.mpr ⟨hi, hd⟩)
  · obtain ⟨i, hi⟩ := card_pos.mp (Nat.lt_trans Nat.zero_lt_one hs)
    have hsub : {i} ⊂ s :=
      ⟨singleton_subset_iff.mpr hi, fun he =>
        not_lt_of_ge (card_le_card he) (by simpa using hs)⟩
    obtain ⟨b, hb, -⟩ := split hsub (singleton_nonempty _)
    exact ⟨b, hb, fun j hj => (h ⟨j, (hmem j).mpr hj⟩).elim⟩

private lemma complete (s : Finset ι) (hs : s.Nonempty) :
    ∃ F : Finset (Mode ι), F.card + 1 = s.card ∧
      (F : Set (Mode ι)).Pairwise (fun x y => Compat x y) ∧
      (∀ x ∈ F, x.support ⊆ s) ∧
      ∀ i, (a i).support ⊆ s → a i ∈ F := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases lt_or_eq_of_le (show 1 ≤ s.card from card_pos.mpr hs) with hc | hc
    · obtain ⟨b, rfl, hb⟩ := root ha hc
      obtain ⟨F, hc₁, hp₁, hs₁, ha₁⟩ := ih _ b.left_ssubset b.left_nonempty
      obtain ⟨G, hc₂, hp₂, hs₂, ha₂⟩ := ih _ b.right_ssubset b.right_nonempty
      have low (x) (hx : x ∈ F ∪ G) : x.Below b :=
        (mem_union.mp hx).imp (hs₁ x) (hs₂ x)
      have hn : b ∉ F ∪ G := fun h => b.not_compat (.inl (low b h))
      have compat (x) (hx : x ∈ F) (y) (hy : y ∈ G) : x.Compat y :=
        .inr (.inr (b.disjoint.mono (hs₁ x hx) (hs₂ y hy)))
      have hd : Disjoint F G := disjoint_left.mpr fun {x} hx hy =>
        x.not_compat (compat x hx x hy)
      refine ⟨insert b (F ∪ G), ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hn, card_union_of_disjoint hd, support,
          card_union_of_disjoint b.disjoint]
        omega
      · rw [coe_insert, Set.pairwise_insert]
        refine ⟨?_, fun x hx _ => ⟨.inr (.inl (low x hx)), .inl (low x hx)⟩⟩
        rw [coe_union, Set.pairwise_union]
        exact ⟨hp₁, hp₂, fun x hx y hy _ =>
          ⟨compat x hx y hy, (compat x hx y hy).symm⟩⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact Subset.refl _
        · exact (low x hx).ssubset.1
      · intro i hi
        rw [mem_insert, mem_union]
        exact (hb i hi).imp id (fun h => Or.imp (ha₁ i) (ha₂ i) h)
    · refine ⟨∅, hc, ?_, ?_, ?_⟩
      · rw [coe_empty]; exact Set.pairwise_empty _
      · simp
      · intro i hi
        exact (not_lt_of_ge (card_le_card hi) (hc ▸ (a i).one_lt_card)).elim

end OAI.MathematicalPhysics.NewtonianGravity.Mode

namespace OAI.MathematicalPhysics.NewtonianGravity.Jacobi

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Fill the remaining slots around a partial merger family. -/
lemma exists_extension (hc : Fintype.card κ + 1 = Fintype.card ι)
    {α : Type} (f : α → κ) (hf : Function.Injective f)
    (a : α → Mode ι) (h : Pairwise fun i j => (a i).Compat (a j)) :
    ∃ j : Jacobi ι κ, ∀ i, j.mode (f i) = a i := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (hc ▸ Nat.succ_pos _)
  let := Fintype.ofInjective f hf
  obtain ⟨F, hc', hp, -, ha⟩ := Mode.complete h Finset.univ Finset.univ_nonempty
  rw [Finset.card_univ, ← hc] at hc'
  let e : κ ≃ F := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Nat.add_right_cancel hc'])
  let g (i : α) : F := ⟨a i, ha i (Finset.subset_univ _)⟩
  have hg : Function.Injective g := by
    intro i j he
    have he' : a i = a j := congrArg Subtype.val he
    by_contra hn
    have hz : (a i).Compat (a j) := h hn
    rw [he'] at hz
    exact (a j).not_compat hz
  obtain ⟨p, hp'⟩ := Equiv.Perm.exists_extending_pair (e ∘ f) g (e.injective.comp hf) hg
  let r := e.trans p
  have hh : Pairwise fun k l => Mode.Compat (r k).val (r l).val :=
    fun {k l} hn => hp (r k).property (r l).property
      ((Subtype.val_injective.comp r.injective).ne hn)
  exact ⟨⟨fun k => r k, hh, hc⟩, fun i => congrArg Subtype.val (hp' i)⟩

lemma nonempty_of_card (hc : Fintype.card κ + 1 = Fintype.card ι) :
    Nonempty (Jacobi ι κ) := by
  obtain ⟨j, -⟩ := exists_extension hc Empty.elim (Function.injective_of_subsingleton _)
    Empty.elim (fun {i} => i.elim)
  exact ⟨j⟩

lemma exists_mode (hc : Fintype.card κ + 1 = Fintype.card ι) (k : κ) (a : Mode ι) :
    ∃ j : Jacobi ι κ, j.mode k = a := by
  obtain ⟨j, hj⟩ := exists_extension hc (fun _ : Unit => k)
    (Function.injective_of_subsingleton _) (fun _ => a)
    (fun {_ _} hn => (hn (Subsingleton.elim ..)).elim)
  exact ⟨j, hj ()⟩

end OAI.MathematicalPhysics.NewtonianGravity.Jacobi

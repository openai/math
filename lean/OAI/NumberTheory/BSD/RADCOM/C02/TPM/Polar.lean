module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Gaussian
import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth

/-!
# Euclidean width inequalities

Both by Minkowski inclusion. `cube` uses all sign flips.
-/

noncomputable section

open scoped RealInnerProductSpace Pointwise Classical
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.HeckeWeil.T (width)

namespace OAI.NumberTheory.BSD.RADCOM.TPM

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

public lemma width_half {s : Finset E} (hs : s.Nonempty) {p a b : E} (h : p+p = a+b) :
    width (insert p (insert a s)) + width (insert p (insert b s)) + width s ≤
      width (insert a s) + width (insert b s) + width (insert p s) := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  change W _ + W _ + W _ ≤ W _ + W _ + W _
  have ne (x : E) (s : Finset E) : (insert x s).Nonempty := Finset.insert_nonempty ..
  rw [← W_add (ne ..) (ne ..), ← W_add ((ne ..).add (ne ..)) hs,
    ← W_add (ne ..) (ne ..), ← W_add ((ne ..).add (ne ..)) (ne ..)]
  apply W_mono
  intro v hv
  obtain ⟨_,hv',z,hz,rfl⟩ := Finset.mem_add.mp hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hv'
  rcases Finset.mem_insert.mp hx with rfl|hx' <;> rcases Finset.mem_insert.mp hy with rfl|hy'
  · rw [h]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.mem_insert_self ..)
      (Finset.mem_insert_self ..)) (Finset.mem_insert_of_mem hz)
  · rw [add_comm _ z, add_comm x, ← add_assoc]
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.mem_insert_of_mem hz) hy')
      (Finset.mem_insert_self ..)
  · rw [add_right_comm x]
    exact Finset.add_mem_add (Finset.add_mem_add hx' (Finset.mem_insert_of_mem hz))
      (Finset.mem_insert_self ..)
  · exact Finset.add_mem_add (Finset.add_mem_add hx' hy') (Finset.mem_insert_of_mem hz)

variable {ι : Type}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma minkowski [Fintype ι] (s : ι → Finset E) (x : E) :
    x ∈ ∑ i, s i ↔ ∃ g : ι → E, (∀ i, g i ∈ s i) ∧ ∑ i, g i = x := by
  have coe (t : Finset ι) : (↑(∑ i ∈ t, s i) : Set E) = ∑ i ∈ t, (s i : Set E) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; ext; simp
    | insert i t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Finset.coe_add, ih]
  rw [← Finset.mem_coe, coe, Set.mem_finsetSum]
  simp

lemma width_sum (s : ι → Finset E) (hs : ∀ i, (s i).Nonempty) (t : Finset ι) :
    width (∑ i ∈ t, s i) = ∑ i ∈ t, width (s i) := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  suffices (∑ i ∈ t, s i).Nonempty ∧ W (∑ i ∈ t, s i) = ∑ i ∈ t, W (s i) from this.2
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨Finset.singleton_nonempty _, W_singleton _⟩
  | insert i t h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, W_add (hs i) ih.1, ih.2]
    exact ⟨(hs i).add ih.1,rfl⟩

end

namespace Tile

public abbrev Axis (m : ℕ) := Fin (m^2)
public abbrev Box (m : ℕ) := EuclideanSpace ℝ (Axis m)
public abbrev Sign (m : ℕ) := Axis m → Bool

variable {m : ℕ}

def σ (i : Sign m) (j : Axis m) : ℝ := if i j then -1 else 1

public def dir (i : Sign m) : Box m := .toLp _ fun j => σ i j / m

public lemma norm_dir (hm : 0 < m) (i : Sign m) : ‖dir i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp [dir, σ, div_pow, apply_ite (· ^ 2), hm.ne']

def flip (i : Sign m) (x : Box m) : Box m := .toLp _ fun j => σ i j * x j

lemma dist_flip (i : Sign m) (x y : Box m) : dist (flip i x) (flip i y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [flip, ← mul_sub, mul_pow]
  simp [σ,apply_ite (· ^ 2)]

def xorPerm (i : Sign m) : Equiv.Perm (Sign m) where
  toFun k j := (i j ^^ k j)
  invFun k j := (i j ^^ k j)
  left_inv k := by ext; simp
  right_inv k := by ext; simp

lemma σ_xor (i k : Sign m) (j : Axis m) :
    σ i j * σ (xorPerm i k) j = σ k j := by
  simp [σ,xorPerm]
  cases i j <;> cases k j <;> simp

variable {K S : Type} [Field K] [DecidableEq S]

public lemma cube (hm : 0 < m) (p : Ice S K) (f : Box m → S)
    (hd : ∀ x y, p.dist (f x) (f y) = dist x y)
    (s : Finset (Box m)) (v : Sign m → Box m) (hv : ∀ i, v i ∈ s) :
    2 * m * ∑ i, ⟪dir i, v i⟫ ≤ Nat.card (Sign m) * p.width (s.image f) := by
  let d (j : Axis m) : ℝ := ∑ i, σ i j * v i j
  let A (j : Axis m) : Finset (Box m) := {PiLp.single 2 j (d j), PiLp.single 2 j (-d j)}
  let B (i : Sign m) := s.image (flip i)
  have sub : ∑ j, A j ⊆ ∑ i, B i := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := (minkowski ..).mp hx
    have ex : ∃ i, ∀ j, g j = PiLp.single 2 j (σ i j * d j) := by
      refine ⟨fun j => decide (g j ≠ PiLp.single 2 j (d j)), fun j => ?_⟩
      simp [σ]
      split_ifs with h
      · exact h
      · exact Finset.mem_singleton.mp ((Finset.mem_insert.mp (hg j)).resolve_left h)
    obtain ⟨i,hi⟩ := ex
    refine (minkowski ..).mpr ⟨fun k => flip k (v (xorPerm i k)),
      fun _ => Finset.mem_image_of_mem _ (hv _), ?_⟩
    ext j
    simp [flip,hi,d]
    rw [← Equiv.sum_comp (xorPerm i) (fun k => σ k j * v k j), Finset.mul_sum]
    simp [← mul_assoc, σ_xor]
  have hs : s.Nonempty := ⟨_,hv default⟩
  have WB (i) : width (B i) = p.width (s.image f) := by
    rw [← p.gaussian convex_univ f (fun _ _ _ _ => hd ..)
        (hs.image (flip i)) (Set.subset_univ _),
      Finset.image_image,
      p.gaussian convex_univ (f ∘ flip i)
        (fun _ _ _ _ => (hd ..).trans (dist_flip ..)) hs (Set.subset_univ _),
      p.gaussian convex_univ f (fun _ _ _ _ => hd ..) hs (Set.subset_univ _)]
  let := borel (Box m)
  have : BorelSpace (Box m) := ⟨rfl⟩
  have w : width (∑ j, A j) ≤ width (∑ i, B i) := W_mono sub
  rw [width_sum A (fun _ => Finset.insert_nonempty ..), width_sum B (fun _ => hs.image _)] at w
  simp only [WB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at w
  refine le_trans (b := ∑ j, 2 * d j) (le_of_eq ?_) ((Finset.sum_le_sum fun j _ => ?_).trans w)
  · simp [d,PiLp.inner_apply,dir,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by field_simp
  · change 2 * d j ≤ W (A j)
    unfold A
    rw [W_pair, PiLp.dist_single_same, Real.dist_eq, sub_neg_eq_add, ← two_mul]
    exact le_abs_self _

end Tile

end OAI.NumberTheory.BSD.RADCOM.TPM

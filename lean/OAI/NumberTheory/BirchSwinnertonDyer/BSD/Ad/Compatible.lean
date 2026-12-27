module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Band
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Compatible linear maps

`PassBands M b c`: a rectangular real matrix maps both endpoint lattices;
on the labels it induces an additive map (on the quotient lattices).
`FitsBands g b c` when invertible compatibly.
-/

open Matrix

variable {α β γ : Type*}

def dyPi (r : α → ℤ) : AddSubgroup (α → ℝ) where
  carrier := {x | ∀ i, x i ∈ dyGrid (r i)}
  zero_mem' _ := AddSubgroup.zero_mem _
  add_mem' hx hy i := AddSubgroup.add_mem _ (hx i) (hy i)
  neg_mem' hx i := AddSubgroup.neg_mem _ (hx i)

namespace Labels

abbrev lo (b : α → Band) (i : α) := (b i).lo
abbrev hi (b : α → Band) (i : α) := (b i).hi

variable (b : α → Band)

lemma low (x : Labels b) : decode b x ∈ dyPi (lo b) :=
  fun i ↦ (b i).decode_grid _

lemma high {x : α → ℝ} (hx : x ∈ dyPi (lo b)) :
    x - decode b (encode b x) ∈ dyPi (hi b) :=
  fun i ↦ (b i).decode_encode_grid (hx i)

lemma encode_congr {x y : α → ℝ} (h : x-y ∈ dyPi (hi b)) :
    encode b x = encode b y :=
  funext fun i ↦ (b i).encode_congr (h i)

lemma encode_add (x : α → ℝ) {y : α → ℝ} (h : y ∈ dyPi (lo b)) :
    encode b (x+y) = encode b x + encode b y :=
  funext fun i ↦ (b i).encode_add _ (h i)

/-- Decode, apply matrix, encode (including flooring). -/
def run [Fintype α] (c : β → Band) (M : Matrix β α ℝ) (x : Labels b) : Labels c :=
  encode c (M *ᵥ decode b x)

@[simp] lemma run_zero [Fintype α] (c : β → Band) (M : Matrix β α ℝ) :
    run b c M 0 = 0 := by simp [run]

lemma run_one [Fintype α] [DecidableEq α] (c : α → Band) (x : Labels b) :
    run b c 1 x = extract c b x := by simp [run]; rfl

end Labels

/-- Maps the lattice at r to the one at s. -/
def GridMap (M : Matrix β α ℝ) (r : α → ℤ) (s : β → ℤ) : Prop :=
  ∀ i j, M i j ∈ dyGrid (s i - r j)

namespace GridMap
variable {M : Matrix β α ℝ} {r : α → ℤ} {s : β → ℤ}

lemma mulVec [Fintype α] (h : GridMap M r s) {x : α → ℝ} (hx : x ∈ dyPi r) :
    M *ᵥ x ∈ dyPi s :=
  fun i ↦ AddSubgroup.sum_mem _ fun j _ ↦ by simpa using dyGrid_mul (h i j) (hx j)

lemma zero (r : α → ℤ) (s : β → ℤ) : GridMap 0 r s :=
  fun _ _ ↦ AddSubgroup.zero_mem _

lemma neg (h : GridMap M r s) : GridMap (-M) r s :=
  fun i j ↦ AddSubgroup.neg_mem _ (h i j)

lemma add {N : Matrix β α ℝ} (h : GridMap M r s) (h' : GridMap N r s) :
    GridMap (M+N) r s :=
  fun i j ↦ AddSubgroup.add_mem _ (h i j) (h' i j)

lemma mono (h : GridMap M r s) {r' s'} (hr : r ≤ r') (hs : s' ≤ s) :
    GridMap M r' s' :=
  fun i j ↦ dyGrid_anti (sub_le_sub (hs i) (hr j)) (h i j)

lemma one [DecidableEq α] (r : α → ℤ) : GridMap 1 r r := by
  intro i j
  rw [one_apply]
  split
  · subst j
    simpa using two_mem_dyGrid 0
  · exact AddSubgroup.zero_mem _

lemma mul [Fintype β] {N : Matrix γ β ℝ} {t : γ → ℤ}
    (h : GridMap N s t) (h' : GridMap M r s) :
    GridMap (N*M) r t :=
  fun i j ↦ AddSubgroup.sum_mem _ fun k _ ↦ by
    have a := dyGrid_mul (h i k) (h' k j)
    rwa [sub_add_sub_cancel] at a

lemma shift (h : GridMap M r s) (k : ℤ) :
    GridMap M (fun i ↦ r i + k) (fun i ↦ s i + k) :=
  fun i j ↦ by simpa using h i j

end GridMap

open Labels

structure PassBands (M : Matrix β α ℝ) (b : α → Band) (c : β → Band) : Prop where
  low : GridMap M (lo b) (lo c)
  high : GridMap M (hi b) (hi c)

namespace Labels
variable [Fintype α] {M : Matrix β α ℝ} {b : α → Band} {c : β → Band}

lemma run_encode (h : GridMap M (hi b) (hi c)) {x : α → ℝ} (hx : x ∈ dyPi (lo b)) :
    run b c M (encode b x) = encode c (M *ᵥ x) := by
  symm
  apply encode_congr
  rw [← mulVec_sub]
  exact h.mulVec (Labels.high b hx)

lemma run_mul [Fintype β] {N : Matrix γ β ℝ} {d : γ → Band}
    (h : GridMap N (hi c) (hi d)) (h' : GridMap M (lo b) (lo c)) (x : Labels b) :
    run b d (N*M) x = run c d N (run b c M x) := by
  unfold run
  rw [← mulVec_mulVec]
  exact (run_encode h (h'.mulVec (low b x))).symm

lemma run_extract {b' : α → Band} (h : GridMap M (hi b) (hi c))
    (h' : lo b ≤ lo b') (x : Labels b') :
    run b c M (extract b b' x) = run b' c M x :=
  run_encode h (fun i ↦ dyGrid_anti (h' i) (low b' x i))

lemma extract_run {c' : β → Band} (h : hi c' ≤ hi c)
    (h' : GridMap M (lo b) (lo c)) (x : Labels b) :
    extract c' c (run b c M x) = run b c' M x :=
  (encode_congr c' (fun i ↦ dyGrid_anti (h i) (high c (h'.mulVec (low b x)) i))).symm

end Labels

namespace PassBands
variable {M : Matrix β α ℝ} {b : α → Band} {c : β → Band}

lemma zero (b : α → Band) (c : β → Band) : PassBands 0 b c :=
  ⟨.zero _ _, .zero _ _⟩

lemma one [DecidableEq α] (b : α → Band) : PassBands 1 b b :=
  ⟨.one _, .one _⟩

lemma neg (h : PassBands M b c) : PassBands (-M) b c :=
  ⟨h.low.neg,h.high.neg⟩

lemma mul [Fintype β] {N : Matrix γ β ℝ} {d : γ → Band}
    (h : PassBands N c d) (h' : PassBands M b c) :
    PassBands (N*M) b d :=
  ⟨h.low.mul h'.low,h.high.mul h'.high⟩

variable [Fintype α]

lemma run_add (h : PassBands M b c) (x y : Labels b) :
    run b c M (x+y) = run b c M x + run b c M y := by
  let u := decode b x
  let v := decode b y
  have ex : encode b u = x := encode_decode ..
  have ey : encode b v = y := encode_decode ..
  rw [← ex, ← ey, ← encode_add _ _ (Labels.low b y),
    run_encode h.high ((dyPi _).add_mem (Labels.low b x) (Labels.low b y)),
    run_encode h.high (Labels.low b x), run_encode h.high (Labels.low b y),
    mulVec_add, encode_add _ _ (h.low.mulVec (Labels.low b y))]

def map (h : PassBands M b c) : Labels b →+ Labels c where
  toFun := run b c M
  map_zero' := run_zero ..
  map_add' := h.run_add

@[simp] lemma map_apply (h : PassBands M b c) (x : Labels b) : h.map x = run b c M x := rfl

end PassBands

section Square
variable [Fintype α] [DecidableEq α]

/-- Matrix identifies two dyadic grids. -/
structure GridIso (g : Matrix α α ℝ) (r s : α → ℤ) : Prop where
  det : g.det ≠ 0
  fwd : GridMap g r s
  bwd : GridMap g⁻¹ s r

variable {g g' : Matrix α α ℝ}

namespace GridIso
variable {r s t : α → ℤ}

lemma one (r : α → ℤ) : GridIso 1 r r :=
  ⟨by simp,.one _,by rw [inv_one]; exact .one _⟩

lemma mul (h : GridIso g s t) (h' : GridIso g' r s) : GridIso (g*g') r t :=
  ⟨by rw [det_mul]; exact mul_ne_zero h.det h'.det,
    h.fwd.mul h'.fwd, by rw [Matrix.mul_inv_rev]; exact h'.bwd.mul h.bwd⟩

lemma inv (h : GridIso g r s) : GridIso g⁻¹ s r :=
  ⟨by simp [det_nonsing_inv,h.det], h.bwd,
    by rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det)]; exact h.fwd⟩

lemma shift (h : GridIso g r s) (k : ℤ) :
    GridIso g (fun i ↦ r i + k) (fun i ↦ s i + k) :=
  ⟨h.det,h.fwd.shift _,h.bwd.shift _⟩

end GridIso

structure FitsBands (g : Matrix α α ℝ) (b c : α → Band) : Prop where
  low : GridIso g (lo b) (lo c)
  high : GridIso g (hi b) (hi c)

namespace FitsBands
variable {b c d : α → Band}

lemma det (h : FitsBands g b c) : g.det ≠ 0 := h.low.det

lemma pass (h : FitsBands g b c) : PassBands g b c := ⟨h.low.fwd,h.high.fwd⟩

lemma one (b : α → Band) : FitsBands 1 b b := ⟨.one _, .one _⟩

lemma mul (h : FitsBands g c d) (h' : FitsBands g' b c) : FitsBands (g*g') b d :=
  ⟨h.low.mul h'.low,h.high.mul h'.high⟩

lemma inv (h : FitsBands g b c) : FitsBands g⁻¹ c b :=
  ⟨h.low.inv,h.high.inv⟩

def map (h : FitsBands g b c) : Labels b ≃+ Labels c where
  toFun := run b c g
  invFun := run c b g⁻¹
  left_inv x := by
    rw [← run_mul h.high.bwd h.low.fwd, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det),
      run_one, extract_self]
  right_inv x := by
    rw [← run_mul h.high.fwd h.low.bwd, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
      run_one, extract_self]
  map_add' := h.pass.run_add

@[simp] lemma map_apply (h : FitsBands g b c) (x : Labels b) :
    h.map x = run b c g x := rfl

@[simp] lemma symm_map_apply (h : FitsBands g b c) (x : Labels c) :
    h.map.symm x = run c b g⁻¹ x := rfl

lemma inv_map (h : FitsBands g b c) : h.inv.map = h.map.symm :=
  AddEquiv.ext fun _ ↦ rfl

lemma mul_map (h : FitsBands g c d) (h' : FitsBands g' b c) :
    (h.mul h').map = h'.map.trans h.map :=
  AddEquiv.ext (run_mul h.high.fwd h'.low.fwd)

end FitsBands

lemma GridMap.det {r s : α → ℤ} (h : GridMap g r s) :
    g.det ∈ dyGrid (∑ i, (s i - r i)) := by
  rw [det_apply]
  refine AddSubgroup.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def]
  refine AddSubgroup.zsmul_mem _ ?_ _
  have aux (a : Finset α) :
      ∏ i ∈ a, g (σ i) i ∈ dyGrid (∑ i ∈ a, (s (σ i) - r i)) := by
    induction a using Finset.induction_on with
    | empty => simpa using two_mem_dyGrid 0
    | @insert i a hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact dyGrid_mul (h _ _) ih
  simpa only [Finset.sum_sub_distrib, Equiv.sum_comp σ s] using aux Finset.univ

lemma GridMap.le_abs_det {r s : α → ℤ} (h : GridMap g r s) (h0 : g.det ≠ 0) :
    (2 : ℝ) ^ (∑ i, (s i - r i)) ≤ |g.det| := by
  rcases lt_or_gt_of_ne h0 with hlt|hgt
  · rw [abs_of_neg hlt]
    exact dyGrid_gap (AddSubgroup.neg_mem _ h.det) (neg_pos.mpr hlt)
  · rw [abs_of_pos hgt]
    exact dyGrid_gap h.det hgt

lemma GridIso.abs_det {r s : α → ℤ} (h : GridIso g r s) :
    |g.det| = (2 : ℝ) ^ (∑ i, (s i - r i)) := by
  apply le_antisymm _ (h.fwd.le_abs_det h.det)
  apply (inv_le_inv₀ (by positivity) (abs_pos.mpr h.det)).mp
  simpa [det_nonsing_inv,Finset.sum_sub_distrib, ← zpow_neg] using h.bwd.le_abs_det h.inv.det

lemma GridIso.ofLeftInv {r s : α → ℤ} (hf : GridMap g r s) (hb : GridMap g' s r)
    (h : g'*g = 1) : GridIso g r s :=
  ⟨det_ne_zero_of_left_inverse h, hf, (Matrix.inv_eq_left_inv h).symm ▸ hb⟩

lemma GridIso.diagonal (r t : α → ℤ) :
    GridIso (Matrix.diagonal fun i ↦ (2 : ℝ)^t i) r (fun i ↦ r i + t i) := by
  apply GridIso.ofLeftInv (g' := Matrix.diagonal fun i ↦ (2:ℝ)^(-t i))
  · intro i j
    rw [diagonal_apply]
    split
    · subst j; simpa using two_mem_dyGrid (t i)
    · exact AddSubgroup.zero_mem _
  · intro i j
    rw [diagonal_apply]
    split
    · subst j; simpa using two_mem_dyGrid (-t i)
    · exact AddSubgroup.zero_mem _
  · simp [diagonal_mul_diagonal]
    funext i
    exact inv_mul_cancel₀ (by positivity)

lemma FitsBands.diagonal (b : α → Band) (t : α → ℤ) :
    FitsBands (Matrix.diagonal fun i ↦ (2 : ℝ)^t i) b (fun i ↦ (b i).shift (t i)) :=
  ⟨GridIso.diagonal _ _,GridIso.diagonal _ _⟩

lemma Labels.decode_run_shift (b : α → Band) (t : α → ℤ) (x : Labels b) (i : α) :
    let c := fun j ↦ (b j).shift (t j)
    decode c (run b c (Matrix.diagonal fun j ↦ (2 : ℝ)^t j) x) i =
      (2 : ℝ) ^ t i * decode b x i := by
  simp only [decode_apply,run,encode_apply,mulVec_diagonal]
  apply Band.decode_encode_box
  · rw [Band.shift_lo, add_comm]
    exact dyGrid_mul (two_mem_dyGrid _) ((b i).decode_grid _)
  · rw [Band.shift_hi, add_comm, zpow_add₀ (by norm_num)]
    have h := (b i).decode_box (x i)
    exact ⟨mul_nonneg (by positivity) h.1, mul_lt_mul_of_pos_left h.2 (by positivity)⟩

end Square

lemma GridMap.integral (M : Matrix β α ℤ) (k : ℤ) :
    GridMap (M.map (Int.castRingHom ℝ)) (fun _ ↦ k) (fun _ ↦ k) :=
  fun i j ↦ mem_dyGrid.mpr ⟨M i j,by simp⟩

lemma PassBands.integral (M : Matrix β α ℤ) (b : Band) :
    PassBands (M.map (Int.castRingHom ℝ)) (fun _ ↦ b) (fun _ ↦ b) :=
  ⟨.integral _ _, .integral _ _⟩

lemma Labels.run_integral [Fintype α] (M : Matrix β α ℤ) (b : Band) (x : α → b.Label) :
    run (fun _ ↦ b) (fun _ ↦ b) (M.map (Int.castRingHom ℝ)) x =
      (M.map (Int.castRingHom b.Label)) *ᵥ x := by
  funext i
  let z : ℤ := ∑ j, M i j * (x j).val
  have h : ((M.map (Int.castRingHom ℝ)) *ᵥ decode (fun _ ↦ b) x) i = z * (2:ℝ)^b.lo := by
    simp [Matrix.mulVec,dotProduct,decode,Band.decode,z,Finset.sum_mul,mul_assoc]
  rw [run,encode_apply,h,b.encode_mul]
  simp [Matrix.mulVec,dotProduct,z]

section
variable [Fintype α] [DecidableEq α]

lemma GridIso.unimodular (M : Matrix α α ℤ) (h : IsUnit M.det) (k : ℤ) :
    GridIso (M.map (Int.castRingHom ℝ)) (fun _ ↦ k) (fun _ ↦ k) :=
  .ofLeftInv (.integral M k) (.integral M⁻¹ k) (by
    rw [← Matrix.map_mul,nonsing_inv_mul M h,Matrix.map_one _ (map_zero _) (map_one _)])

lemma FitsBands.unimodular (M : Matrix α α ℤ) (h : IsUnit M.det) (b : Band) :
    FitsBands (M.map (Int.castRingHom ℝ)) (fun _ ↦ b) (fun _ ↦ b) :=
  ⟨GridIso.unimodular _ h _,GridIso.unimodular _ h _⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

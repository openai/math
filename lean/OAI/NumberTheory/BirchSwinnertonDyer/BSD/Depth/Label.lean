module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- A depth propagation label: closed delay interval and rate budget. -/
@[ext] structure Label where
  a : ℝ
  b : ℝ
  K : ℝ
  ab : a ≤ b
  pos : 0 < K

/-- Regularity at a given indexing cost. -/
structure Regular {I : Type*} (u : I → ℝ) (l : I → Label) : Prop where
  a : Poly u fun i => (l i).a
  b : Poly u fun i => (l i).b
  logK : Poly u fun i => Real.log (l i).K

namespace Label

/-- Threshold input depth based on output depth (maximized over the interval). -/
def s (l : Label) (y : ℝ) : ℝ :=
  max (Real.exp (-l.a) * y) (Real.exp (-l.b) * y)

/-- Depth propagation weight for an entry (input, output). -/
def phi (l : Label) (x y : ℝ) : ℝ :=
  -(max (x - l.s y) 0 / l.K)

/-- Label with singleton delay. -/
def single (a K : ℝ) (h : 0 < K) : Label := ⟨a, a, K, le_rfl, h⟩

def basic : Label := single 0 1 one_pos

instance : Inhabited Label := ⟨basic⟩

@[simp] lemma single_a (a K : ℝ) (h) : (single a K h).a = a := rfl
@[simp] lemma single_b (a K : ℝ) (h) : (single a K h).b = a := rfl
@[simp] lemma single_K (a K : ℝ) (h) : (single a K h).K = K := rfl

@[simp] lemma basic_a : basic.a = 0 := rfl
@[simp] lemma basic_b : basic.b = 0 := rfl
@[simp] lemma basic_K : basic.K = 1 := rfl

instance : SemilatticeSup Label where
  le l m := m.a ≤ l.a ∧ l.b ≤ m.b ∧ l.K ≤ m.K
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  le_antisymm _ _ h₁ h₂ := Label.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2.1 h₂.2.1)
    (le_antisymm h₁.2.2 h₂.2.2)
  sup l m :=
    ⟨min l.a m.a, max l.b m.b, max l.K m.K,
      (min_le_left ..).trans (l.ab.trans (le_max_left ..)),
      l.pos.trans_le (le_max_left ..)⟩
  le_sup_left _ _ := ⟨min_le_left .., le_max_left .., le_max_left ..⟩
  le_sup_right _ _ := ⟨min_le_right .., le_max_right .., le_max_right ..⟩
  sup_le _ _ _ h₁ h₂ := ⟨le_min h₁.1 h₂.1, max_le h₁.2.1 h₂.2.1, max_le h₁.2.2 h₂.2.2⟩

lemma le_iff {l m : Label} :
    l ≤ m ↔ m.a ≤ l.a ∧ l.b ≤ m.b ∧ l.K ≤ m.K := .rfl

@[simp] lemma sup_a (l m : Label) : (l ⊔ m).a = min l.a m.a := rfl
@[simp] lemma sup_b (l m : Label) : (l ⊔ m).b = max l.b m.b := rfl
@[simp] lemma sup_K (l m : Label) : (l ⊔ m).K = max l.K m.K := rfl

instance : Mul Label where
  mul l m :=
    ⟨l.a + m.a, l.b + m.b, max l.K (Real.exp (-l.a) * m.K),
      add_le_add l.ab m.ab, l.pos.trans_le (le_max_left ..)⟩

@[simp] lemma mul_a (l m : Label) : (l * m).a = l.a + m.a := rfl
@[simp] lemma mul_b (l m : Label) : (l * m).b = l.b + m.b := rfl
@[simp] lemma mul_K (l m : Label) : (l * m).K = max l.K (Real.exp (-l.a) * m.K) := rfl

instance : Semigroup Label where
  mul_assoc l m n := by
    refine Label.ext (add_assoc ..) (add_assoc ..) ?_
    simp only [mul_K, mul_a]
    rw [neg_add, Real.exp_add, mul_assoc, max_assoc, mul_max_of_nonneg _ _ (Real.exp_pos _).le]

structure ChainBound {n : ℕ} (l : Fin n → Label) (m : Label) : Prop where
  lo : m.a ≤ ∑ k, (l k).a
  hi : ∑ k, (l k).b ≤ m.b
  budget : ∀ k, Real.exp (-(∑ j ∈ Finset.univ.filter (· < k), (l j).a)) * (l k).K ≤ m.K

/-- Canonical label for composites. -/
def chain {n : ℕ} (l : Fin n → Label) : Label where
  a := ∑ k, (l k).a
  b := ∑ k, (l k).b
  K := if h : (Finset.univ : Finset (Fin n)).Nonempty then
          Finset.univ.sup' h fun k =>
            Real.exp (-(∑ j ∈ Finset.univ.filter (· < k), (l j).a)) * (l k).K
        else 1
  ab := Finset.sum_le_sum fun _ _ => Label.ab _
  pos := by
    split
    · next h =>
      refine (Finset.lt_sup'_iff h).2 ?_
      rcases h with ⟨k,hk⟩
      exact ⟨k, hk, mul_pos (Real.exp_pos _) (l k).pos⟩
    · exact one_pos

@[simp] lemma chain_a {n : ℕ} (l : Fin n → Label) :
    (chain l).a = ∑ k, (l k).a := rfl

@[simp] lemma chain_b {n : ℕ} (l : Fin n → Label) :
    (chain l).b = ∑ k, (l k).b := rfl

lemma chainBound_chain {n : ℕ} (l : Fin n → Label) : ChainBound l (chain l) := by
  refine ⟨le_rfl, le_rfl, fun k => ?_⟩
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k, Finset.mem_univ k⟩
  simp only [chain, _root_.dite_eq_left h]
  exact Finset.le_sup' (f := fun k =>
    Real.exp (-(∑ j ∈ Finset.univ.filter (· < k), (l j).a)) * (l k).K) (Finset.mem_univ k)

lemma s_of_nonneg (l : Label) {y : ℝ} (h : 0 ≤ y) :
    l.s y = Real.exp (-l.a) * y :=
  max_eq_left <| mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg l.ab)) h

lemma s_of_nonpos (l : Label) {y : ℝ} (h : y ≤ 0) :
    l.s y = Real.exp (-l.b) * y :=
  max_eq_right <| mul_le_mul_of_nonpos_right
    (Real.exp_le_exp.mpr (neg_le_neg l.ab)) h

@[simp] lemma s_single (a K : ℝ) (h) (y : ℝ) :
    (single a K h).s y = Real.exp (-a) * y := max_self _

@[simp] lemma s_basic (y : ℝ) : basic.s y = y := by simp [basic]

@[simp] lemma s_zero (l : Label) : l.s 0 = 0 := by simp [s]

lemma s_mono {l m : Label} (h : l ≤ m) (y : ℝ) : l.s y ≤ m.s y := by
  rcases le_total 0 y with hy | hy
  · rw [s_of_nonneg _ hy, s_of_nonneg _ hy]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h.1)) hy
  · rw [s_of_nonpos _ hy, s_of_nonpos _ hy]
    exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (neg_le_neg h.2.1)) hy

lemma phi_nonpos (l : Label) (x y : ℝ) : l.phi x y ≤ 0 :=
  neg_nonpos.mpr (div_nonneg (le_max_right ..) l.pos.le)

lemma phi_eq_zero {l : Label} {x y : ℝ} (h : x ≤ l.s y) :
    l.phi x y = 0 := by
  rw [phi, max_eq_right (sub_nonpos.mpr h), zero_div, neg_zero]

@[simp] lemma phi_basic (x y : ℝ) :
    basic.phi x y = -(max (x - y) 0) := by simp [phi]

@[simp] lemma phi_single (a K : ℝ) (h) (x y : ℝ) :
    (single a K h).phi x y = -(max (x - Real.exp (-a) * y) 0 / K) := by simp [phi]

lemma phi_le_phi {l m : Label} {x y : ℝ} (h : l.s y ≤ m.s y) (h' : l.K ≤ m.K) :
    l.phi x y ≤ m.phi x y := by
  unfold phi
  exact neg_le_neg (div_le_div₀ (le_max_right ..)
    (max_le_max_right _ (sub_le_sub_left h _)) l.pos h')

lemma phi_mono {l m : Label} (h : l ≤ m) (x y : ℝ) : l.phi x y ≤ m.phi x y :=
  phi_le_phi (s_mono h y) h.2.2

end Label

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

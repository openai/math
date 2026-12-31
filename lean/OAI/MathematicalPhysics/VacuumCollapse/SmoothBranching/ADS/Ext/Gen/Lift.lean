module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core

/-!
# Leaving the planar locus

An elementary balanced perturbation for using the planar seeds (F A3):
obtain full rank of momentum columns (and optionally a prescribed
half-incidence row) by scattering just two legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen

set_option autoImplicit false

noncomputable section

open Filter Topology

variable {σ : Type}

@[expose] public def liftK (t : σ → V2 ℝ) : Matrix (Fin 4) σ ℝ :=
  Matrix.of fun a i => momenta 1 t 1 i a

@[expose] public def liftKPlus [DecidableEq σ] (I : Finset σ)
    (t : σ → V2 ℝ) : Matrix (Fin 5) σ ℝ :=
  Matrix.of (Fin.snoc (liftK t) (fun i => if i ∈ I then 1 else 0))

open scoped Matrix

public theorem liftK_mulVec [Fintype σ] (t : σ → V2 ℝ) (w : σ → ℝ) :
    liftK t *ᵥ w = Tree.mom (momenta 1 t w) Finset.univ := by
  ext
  simp [liftK, Matrix.mulVec, dotProduct, Tree.mom, momenta, SW.Rosen.mom, mul_comm]

set_option backward.isDefEq.respectTransparency.types false in
public theorem liftKPlus_mulVec [Fintype σ] [DecidableEq σ] (I : Finset σ)
    (t : σ → V2 ℝ) (w : σ → ℝ) :
    liftKPlus I t *ᵥ w =
      Fin.snoc (Tree.mom (momenta 1 t w) Finset.univ) (∑ i ∈ I, w i) := by
  rw [← liftK_mulVec]
  ext a
  induction a using Fin.lastCases with
  | last =>
      simp only [liftKPlus, Matrix.mulVec, Matrix.of_apply, Fin.snoc_last]
      simp [dotProduct]
  | cast i => simp [liftKPlus, Matrix.mulVec]

namespace LiftTools

open Matrix in
public theorem right_inv [Fintype σ] {n : ℕ} (A : Matrix (Fin n) σ ℝ)
    (h : ∀ v, Aᵀ *ᵥ v = 0 → v = 0) :
    ∃ P : Matrix σ (Fin n) ℝ, A * P = 1 := by
  classical
  obtain ⟨g, hg⟩ := (toLin' Aᵀ).exists_leftInverse_of_injective <|
    LinearMap.ker_eq_bot'.mpr h
  refine ⟨(toLin'.symm g)ᵀ, transpose_injective ?_⟩
  apply toLin'.injective
  rw [transpose_mul, transpose_transpose, toLin'_mul, LinearEquiv.apply_symm_apply,
    transpose_one, toLin'_one, hg]

public theorem quadratic {a b c x y z : ℝ} (h1 : a + b * x + c * x ^ 2 / 2 = 0)
    (h2 : a + b * y + c * y ^ 2 / 2 = 0) (h3 : a + b * z + c * z ^ 2 / 2 = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have : c = 0 := (mul_eq_zero.mp (show (x - y) * (x - z) * (y - z) * c = 0 by
    linear_combination 2*(y-z)*h1 + 2*(z-x)*h2 + 2*(x-y)*h3)).resolve_left (by
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))
        (sub_ne_zero.mpr hyz))
  subst c
  have : b = 0 := (mul_eq_zero.mp (show (x - y) * b = 0 by
    linear_combination h1 - h2)).resolve_left (sub_ne_zero.mpr hxy)
  subst b
  simpa using h1

open SW.Rosen in
public theorem mom_format (x : V2 ℝ) (a : ℝ) :
    mom 1 x a = a • ![1, x 0, x 1, ((x 0)^2 + (x 1)^2) / 2] := by
  have : omega 1 x = ((x 0)^2 + (x 1)^2) / 2 := by
    simp [omega, dotProduct, Fin.sum_univ_two, EE.half]
    ring
  rw [mom, vec, this]

end LiftTools

open LiftTools

/-- Columns on `J` span. -/
def Spans (J : Finset σ) (t : σ → V2 ℝ) : Prop :=
  ∀ v, (∀ i ∈ J, ((liftK t)ᵀ *ᵥ v) i = 0) → v = 0

theorem spanning {J L : Finset σ} (hs : L ⊆ J) (hl : 2 < L.card)
    {t : σ → V2 ℝ} {u : σ → ℝ} (hu : Function.Injective u)
    (h : ∀ i ∈ L, t i = line u i) {i} (hi : i ∈ J) (hm : t i 1 ≠ 0) :
    Spans J t := by
  obtain ⟨j, hj, k, hk, p, hp, hjk, hjp, hkp⟩ := Finset.two_lt_card.mp hl
  intro v hv
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, liftK, momenta, mom_format] at hv
  have hq s (hs' : s ∈ L) : v 0 + v 1 * u s + v 3 * (u s)^2 / 2 = 0 := by
    have e := hv s (hs hs')
    simp [h s hs', line] at e
    linear_combination e
  obtain ⟨h0, h1, h3⟩ := quadratic (hq j hj) (hq k hk) (hq p hp)
    (hu.ne hjk) (hu.ne hjp) (hu.ne hkp)
  have h2 : v 2 = 0 := by simpa [h0, h1, h3, hm] using hv i hi
  ext a
  fin_cases a <;> assumption

/-- Deflection in velocity space with weights sum `s` and velocities difference `d`. -/
def bump (d s t : ℝ) : V2 ℝ :=
  ![-2 * d * s * t^2 / (1 + (s*t)^2), 2 * d * t / (1 + (s*t)^2)]

theorem bump_null (d s t : ℝ) :
    2 * d * bump d s t 0 + s * (bump d s t 0 ^ 2 + bump d s t 1 ^ 2) = 0 := by
  simp only [bump, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

open SW.Rosen in
theorem scatter (x y a b t : ℝ) :
    let v := bump (x - y) (a + b) t
    mom 1 (![x, 0] + b • v) a + mom 1 (![y, 0] - a • v) b =
      mom 1 ![x, 0] a + mom 1 ![y, 0] b := by
  intro v
  have hv : 2 * (x-y) * v 0 + (a+b) * (v 0 ^ 2 + v 1 ^ 2) = 0 := bump_null ..
  ext i
  fin_cases i <;> simp [mom_format, Matrix.vecHead, Matrix.vecTail]
  · ring
  · ring
  · linear_combination a*b/2*hv

theorem bump_lim (d s : ℝ) :
    Tendsto (bump d s) (𝓝 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hc : Continuous (fun t => bump d s t i) := by
    have hd : ∀ t, 1 + (s*t)^2 ≠ 0 := fun _ => by positivity
    fin_cases i <;> simp [bump] <;> fun_prop
  have hz : bump d s 0 i = 0 := by fin_cases i <;> simp [bump]
  simpa [hz] using hc.tendsto 0

variable [Fintype σ] {u w : σ → ℝ} {I : Finset σ} {S : Set (σ → ℤ)}

theorem lift_rank (h : Gaps I u w S) (J : Finset σ) (hn : 6 ≤ J.card) :
    ∃ᶠ t in 𝓝 (line u), Tree.mom (momenta 1 t w) Finset.univ = 0 ∧ Spans J t := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < J.card by omega)
  let v := bump (u i - u j) (w i + w j)
  let T (z : ℝ) (k : σ) : V2 ℝ :=
    if k = i then line u i + w j • v z
    else if k = j then line u j - w i • v z
    else line u k
  have hT : Tendsto T (𝓝 0) (𝓝 (line u)) := by
    have hv : Tendsto v (𝓝 0) (𝓝 0) := bump_lim ..
    rw [tendsto_pi_nhds]
    intro k
    unfold T
    split_ifs with h1 h2
    · subst k
      simpa using (hv.const_smul (w j)).const_add (line u i)
    · subst k
      simpa using tendsto_const_nhds (x := line u j) |>.sub (hv.const_smul (w i))
    · exact tendsto_const_nhds
  apply (hT.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  constructor
  · rw [← h.conserve]
    unfold Tree.mom
    simp only [← Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset σ))]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro k hk
      simp at hk
      simp [momenta, T, hk]
    · rw [Finset.sum_pair hij, Finset.sum_pair hij]
      simp only [momenta, T, ↓reduceIte, hij.symm]
      exact scatter ..
  · have hl : 2 < ((J.erase i).erase j).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        Finset.card_erase_of_mem hi]
      omega
    refine spanning ((Finset.erase_subset ..).trans (Finset.erase_subset ..))
      hl h.distinct ?_ hi ?_
    · intro k hk
      simp at hk
      simp [T, hk]
    · have : v z 1 ≠ 0 := by
        have hd : 1 + ((w i + w j)*z)^2 ≠ 0 := by positivity
        simpa [v, bump, hd, hz, sub_eq_zero] using h.distinct.ne hij
      simpa [T, line, Matrix.vecHead, Matrix.vecTail, h.nonzero]

public theorem Gaps.lift (h : Gaps ∅ u w S) (hn : 6 ≤ Fintype.card σ) :
    ∃ᶠ t in 𝓝 (line u), liftK t *ᵥ w = 0 ∧ ∃ P : Matrix σ (Fin 4) ℝ, liftK t * P = 1 := by
  refine (lift_rank h Finset.univ (by simpa)).mono ?_
  rintro t ⟨hc, ht⟩
  rw [liftK_mulVec]
  exact ⟨hc, right_inv _ fun v hv => ht v fun i _ => congrFun hv i⟩

set_option backward.isDefEq.respectTransparency.types false in
public theorem Gaps.liftPlus [DecidableEq σ] (h : Gaps I u w S)
    (hi : 6 ≤ I.card) (hj : 6 ≤ Iᶜ.card) :
    ∃ᶠ t in 𝓝 (line u), liftKPlus I t *ᵥ w = 0 ∧
      ∃ P : Matrix σ (Fin 5) ℝ, liftKPlus I t * P = 1 := by
  refine (lift_rank h Iᶜ hj).mono ?_
  rintro t ⟨hc, ht⟩
  rw [liftKPlus_mulVec, hc, h.half]
  constructor
  · ext i
    induction i using Fin.lastCases <;> first | exact Fin.snoc_last .. | exact Fin.snoc_castSucc ..
  apply right_inv
  intro v hv
  let v₀ : Fin 4 → ℝ := fun i => v i.castSucc
  have hv' (i : σ) :
      ((liftK t)ᵀ *ᵥ v₀) i + (if i ∈ I then 1 else 0) * v (Fin.last 4) = 0 := by
    have e := congrFun hv i
    simp only [liftKPlus, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply] at e
    rw [Fin.sum_univ_castSucc] at e
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at e
    exact e
  have h0 : v₀ = 0 := ht v₀ fun i hi => by simpa [Finset.mem_compl.mp hi] using hv' i
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  ext j
  induction j using Fin.lastCases with
  | cast j => exact congrFun h0 j
  | last => simpa [h0, hi] using hv' i

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen
